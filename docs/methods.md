# Methods (D7)

A method is a plugin behind the contract in `python/dynacert/methods/contract.py`:

1. `applies(model, spec) -> Applies`: yes, or no with a reason the user can read.
2. `search(model, spec) -> Candidate | None`: untrusted proof data. `Candidate.bounds` maps
   each guarantee id to the bound the candidate would prove (exact `Fraction`s, rounded as
   DynaCert 1 rounds); `Candidate.data` holds the method's matrices, multipliers, levels,
   regions and witnesses.
3. `emit(candidate, model, spec, claim=None) -> str`: Cert.lean, through `dynacert.emit`
   (D16): `dynacert.emit.emit(candidate, claim, model=model)`. The certificate is stated about
   the claim's `Problem` (Spec.lean's `def problem`), so the claim is required. Emitters exist
   for `lmi` (single LTI model, fixed start), `sector` and `compose` (QC blocks, atoms `unit`
   and `sin`); `polyhedral` and `switched` still raise `NotImplementedError`.

`portfolio()` lists the registered methods cheapest first.

| method | cost | handles | search (copied from DynaCert 1) |
|---|---|---|---|
| `lmi` | 10 | linear in error coordinates; parameters multi-affine (polytopic) | `search/linear.py` (`linear_problem`, `lti_search`), `search/lti.py`, `search/symmetry.py` |
| `polyhedral` | 20 | single LTI model (no uncertain parameters) | `search/polyhedral.py`, 128 facets (DynaCert 1 default) |
| `switched` | 30 | `if`-expressions between linear modes in one frame | `search/switched.py` + `lti.certify_polytopic` over the modes |
| `sector` | 40 | nonlinear atoms about an equilibrium | `search/sector.py` (region fixed point, `certify_grow`) |
| `compose` | 45 | `sector`, decomposed across a cut | `search/cuts.py` (cut choice, Proposition 2, ADMM) + `search/sector.py` |

## Inputs: `Model` and `Spec` only

Methods read `dynacert.model.Model` and `dynacert.spec.sets.Spec`, never annotations. The
ported search code still speaks DynaCert 1's spec (`search/spec1.py`); `spec1.from_spec` turns
a `sets.Spec` into that view, one entry per scalar component (the form DynaCert 1's
`scalarize.spec` produces):

| `sets` class | DynaCert 1 view |
|---|---|
| `PeakBounded(targets, bound)` | one `Disturbance` per target |
| `BallBounded` | one `norm = "2"` disturbance on the array (refused, as in DynaCert 1) |
| `Interval(target, min, max)` | `Uncertain` |
| `Box(targets, min, max)` | one `InitialBox` per target |
| `Reference(targets, order, start)` | one `Reference` per derivative, linked by `derivative` |
| `Bound` / `Upper` / `Lower` | its target is certified; bound b, b, -b respectively |
| `VaryingInterval`, `ReferenceEnvelope` | not supported by the ported code (`applies` says so) |

Targets are resolved against the model: a name the model has is used as is; otherwise a
`<plant>.` prefix (`Spec.plant`) is stripped, so the same methods work whether the front end
hands over the plant model or names under the plant instance. A finite guarantee limit that the
bound does not meet is reported in `Candidate.notes` (the verdict belongs to `verdict.py`).

Results are cached per `(model, spec)` object pair, so `applies` and `search` (and `lmi` and
`polyhedral`, which share the linear problem) do the symbolic work once;
`methods.common.clear_cache()` drops it.

## DynaCert 1 oracle inputs (`methods/dc1_oracle.py`)

`dc1_oracle.from_sympy(model_sympy.py)` loads a DynaCert 1 certificate directory's saved sympy
export (the export its certificate was searched on) and maps the DynaCert 1 spec saved in it
(`__Dynacert` annotation data in the export, read by `search.spec1.from_model`; no rumoca
compile) to `sets` classes. It feeds the oracle comparison, `tests/test_methods.py` and
`emit/handbuilt.py`. DynaCert 1 annotated `.mo` sources are no longer compiled.

| annotation | `sets` |
|---|---|
| `disturbance(bound = b)` | `PeakBounded` (array: one target per component) |
| `disturbance(bound = b, norm = "2")` | `BallBounded` |
| `uncertain(min, max)` | `Interval` per component, nominal = the parameter's value |
| `initialSet(min, max)` | `Box`, nominal = start values |
| `reference(derivative = ..., start = ...)` | one `Reference` chain `r, r', ...`, `order` = chain length - 1 |
| `certify` | `Bound`, `id` = variable (component) name, `limit = +inf` placeholder |
| model `horizon` | `Spec.horizon` |
| model `method` | dropped (the portfolio decides) |

`Spec.plant` is "" (the DynaCert 1 model is the plant). Coverage: on all 67 DynaCert 1
certificate directories with a sympy export, `spec1.from_spec(dc1_oracle.to_spec(...))` reproduces
DynaCert 1's own (scalarized) spec exactly.

## Automatic coordinate closure (lmi, polyhedral, switched)

DynaCert 1 used one error coordinate per certified output and refused unless their span was
closed under the dynamics, so users certified `e` *and* `ev`. A 2.0 spec names only the
guarantees, so `search/linear.py:close_coordinates` builds the frame: the guaranteed outputs
`y_i = c_i·s` (s = states and references with a declared derivative) seed it, and each
coordinate's time derivative, computed from the eliminated model equations with reference
derivatives taken along the `Reference` chain, is added while it leaves the span. The
derivative's part on `s` is split by monomials in the uncertain parameters, and each rational
vector outside the span (exact echelon basis) becomes a coordinate named `der(y)`, `der2(y)`,
... Disturbances go to `B`; the free top reference input must cancel. At most one coordinate per
state is added. Refusals say why, e.g. "y's derivatives depend on the free reference input
a_ref (the top of its chain; nothing bounds it, so it must cancel)". Added coordinates carry no
guarantee; bounds are reported for the guarantees only. Seed forms come first and unchanged, so
a frame DynaCert 1 accepted is untouched (oracle run below: still all exact).

`examples/ClosedLoop/ClosedLoopTracking.mo` (one guarantee, `e = plant.x - ref.y[1]`, c in
[0.1, 0.3], x0 box, |d| <= 1): frame (e.u, der(e.u)), polytopic over 2 vertices,
lmi bound |e.u| <= 1349/1445 ~ 0.934 (limit 1.0). polyhedral refuses (uncertain parameter, v1).

## Differences from DynaCert 1 (search only)

- No Lean text is passed to the search. `linear_problem` skips the decimal-literal list
  (emitter-only) and `switched` groups `Piecewise` atoms by their sympy condition chain instead
  of rumoca's Lean condition text; the emitter will match conditions to Lean.
- `polyhedral` no longer requires a current lmi certificate (DynaCert 1 reused the lmi link
  proof in Lean; that is an emission concern).
- `lmi.applies` is structural (linear problem builds); DynaCert 1's `assess` also ran the
  search. A failed search is `search() -> None`.
- `compose` skips DynaCert 1's per-member central SDP that was computed only for its sidecar
  statistics.
- Not ported: `layered` (cost 12 in DynaCert 1), `lie`, `funnel` and the Lean emitters.

## Oracle comparison

`python/dynacert/methods/oracle_compare.py` runs, for every DynaCert 1 certificate of a ported
method (`../dynacert/certs/Certs/*/certificates.json`), the ported method on the
`(Model, Spec)` of that certificate's `model_sympy.py` (`dc1_oracle.from_sympy`), and compares
bounds per output (a certificate without a sympy export is reported as a load error):

    PYTHONPATH=python /usr/bin/python3 -m dynacert.methods.oracle_compare --markdown

Result (2026-11-11, DYNACERT_WORKERS=2, inputs from each certificate's model_sympy.py):
**74 comparisons over 66 models, all exact** (same rationals as DynaCert 1;
no rounding differences, no refusals). Nothing was skipped: the slowest is Quadrotor3D compose
(~140 s, joint ADMM + exact rounding). Not compared: certificates of unported methods
(layered: ThreeZoneRadiant, TwinDriveShaft, TwoMassLayered; lie: GeoServicerTracking,
SpacecraftTracking; funnel: RobotArmSwingFunnel, PendulumPID) and directories without a
certificates.json (ClosedLoopUncertain, QuadrotorTracking, the full-stack quadrotor).
(A former `--export` mode recompiled DynaCert 1's annotated `source.mo` with rumoca; it was
removed with the annotation readers, 2026-12.)

| model | method | old bound | new bound | match? | search time (s) |
|---|---|---|---|---|---|
| AdaptiveCruiseGap | lmi | e 3.20289; dv 3.43298; a_ego 2.95065 | e 3.20289; dv 3.43298; a_ego 2.95065 | exact | 0.93 |
| AircraftPitchShortPeriod | lmi | alpha 0.0340655; q 0.0414088; theta 0.0130328; de 0.036102 | alpha 0.0340655; q 0.0414088; theta 0.0130328; de 0.036102 | exact | 0.53 |
| AnesthesiaDepthPKPD | lmi | A1 14.3048; A2 4.30929; A3 12.3161; Ce 0.300882; xi 0.0167513 | A1 14.3048; A2 4.30929; A3 12.3161; Ce 0.300882; xi 0.0167513 | exact | 1.09 |
| AsymmetricDamper | switched | x 0.451637; v 0.894185 | x 0.451637; v 0.894185 | exact | 0.44 |
| BatteryPackThermalFan | lmi | dTc 2.22103; dfan 50.6447 | dTc 2.22103; dfan 50.6447 | exact | 0.43 |
| BuckConverterPI | lmi | z 0.131157; e 0.761001; ei 5.39121 | z 0.131157; e 0.761001; ei 5.39121 | exact | 0.48 |
| BumpStopSuspension | switched | x 0.832692; v 2.02159 | x 0.832692; v 2.02159 | exact | 0.83 |
| CNCFeedAxis | lmi | e 0.315755; ev 41.4059; ei 0.00577965 | e 0.315755; ev 41.4059; ei 0.00577965 | exact | 0.39 |
| CSTRTemperatureLinearized | lmi | dCa 0.205576; dT 3.47442; dTc 7.222 | dCa 0.205576; dT 3.47442; dTc 7.222 | exact | 0.38 |
| CanalPoolLevelPI | lmi | dy 0.286979; dqc 47.5974 | dy 0.286979; dqc 47.5974 | exact | 0.38 |
| CartRingUncertain | lmi | x1 0.335744; x2 0.335744; x3 0.335744; x4 0.335744 | x1 0.335744; x2 0.335744; x3 0.335744; x4 0.335744 | exact | 4.04 |
| ChilledWaterSupplyPI | lmi | dTs 0.425631; dTr 1.05583; dQch 230.82 | dTs 0.425631; dTr 1.05583; dQch 230.82 | exact | 0.45 |
| ClosedLoop | lmi | e 0.843764; ev 1.43073 | e 0.843764; ev 1.43073 | exact | 0.37 |
| ClosedLoop | polyhedral | e 0.828123; ev 1.42188 | e 0.828123; ev 1.42188 | exact | 7.27 |
| ClosedLoopComposed | lmi | e 0.202381; ev 0.652533 | e 0.202381; ev 0.652533 | exact | 0.47 |
| ClosedLoopComposed | polyhedral | e 0.201992; ev 0.665945 | e 0.201992; ev 0.665945 | exact | 7.82 |
| ClosedLoopInitial | lmi | e 1.23453; ev 2.08504 | e 1.23453; ev 2.08504 | exact | 1.05 |
| CraneHoistSwing | sector | phi 0.035074; e 0.03403 | phi 0.035074; e 0.03403 | exact | 0.92 |
| CraneHoistSwing | compose | phi 0.035078; e 0.034033 | phi 0.035078; e 0.034033 | exact | 5.42 |
| CraneTwoAxisSwing | sector | phi1 0.035075; phi2 0.021044; e 0.03403 | phi1 0.035075; phi2 0.021044; e 0.03403 | exact | 2.77 |
| CraneTwoAxisSwing | compose | phi1 0.035083; phi2 0.021049; e 0.034036 | phi1 0.035083; phi2 0.021049; e 0.034036 | exact | 15.56 |
| DockingAllAnnotations | lmi | e 0.119479; ev 0.164568 | e 0.119479; ev 0.164568 | exact | 1.26 |
| DynamicPositioningSurge | lmi | x 0.96917; u 0.167247; xi 27.2154 | x 0.96917; u 0.167247; xi 27.2154 | exact | 0.5 |
| FlexibleJointServo | lmi | e_l 0.0587917; ev_l 0.464325; e_s 4.81741; ev_s 103.781 | e_l 0.0587917; ev_l 0.464325; e_s 4.81741; ev_s 103.781 | exact | 0.7 |
| GainScheduledPI | switched | w 0.324047; z 0.192464; u 1.25081 | w 0.324047; z 0.192464; u 1.25081 | exact | 0.44 |
| GantryPayload | lmi | x 0.00514697; v 0.0574958; xi 0.00136454 | x 0.00514697; v 0.0574958; xi 0.00136454 | exact | 0.55 |
| GearshiftElseifChain | switched | w 0.452116; u 3.59084 | w 0.452116; u 3.59084 | exact | 0.54 |
| GimbalThreeAxis | lmi | th[1] 0.0712335; th[2] 0.0575767; th[3] 0.0626706 | th[1] 0.0712335; th[2] 0.0575767; th[3] 0.0626706 | exact | 0.66 |
| GlucoseInsulinPI | lmi | G 155.495; Xs 499.177; I 129.211; xi 118.86 | G 155.495; Xs 499.177; I 129.211; xi 118.86 | exact | 0.48 |
| GreenhouseClimate | lmi | Ta 16.9014; Ts 3.53689; xi 2.29749 | Ta 16.9014; Ts 3.53689; xi 2.29749 | exact | 0.58 |
| GridFrequencyDroopAGC | lmi | df 0.0139555; dPm 0.189422; dPc 0.156053 | df 0.0139555; dPm 0.189422; dPc 0.156053 | exact | 0.46 |
| HardDiskTrackFollow | lmi | y 5.88902; v 18.7502; q 0.0908543; qd 2.42179; xi 3.88301 | y 5.88902; v 18.7502; q 0.0908543; qd 2.42179; xi 3.88301 | exact | 0.59 |
| HeatExchangerOutletPI | lmi | dT 4.13005; dTh 5.73148 | dT 4.13005; dTh 5.73148 | exact | 0.42 |
| InvertedPendulumHold | sector | th 0.071313; w 0.211694 | th 0.071313; w 0.211694 | exact | 0.47 |
| IrrigationSoilMoisture | lmi | th1 1.20911; th2 2.14019; w 4.57347; xi 1.9171 | th1 1.20911; th2 2.14019; w 4.57347; xi 1.9171 | exact | 0.53 |
| LaneKeepingLateral | lmi | e_y 0.256434; e_psi 0.0367549 | e_y 0.256434; e_psi 0.0367549 | exact | 0.54 |
| LunarHopperHover | sector | ex 0.033526; th 0.044617 | ex 0.033526; th 0.044617 | exact | 6.62 |
| MotorCommandOutput | lmi | w 1.16045; u 2.3209 | w 1.16045; u 2.3209 | exact | 0.35 |
| OvenWarmStartFunnel | lmi | T 2.41809 | T 2.41809 | exact | 0.86 |
| PathFollowScheduled | sector | y 0.050357; psi 0.030562 | y 0.050357; psi 0.030562 | exact | 2.16 |
| PayloadLiftUncertain | lmi | z 0.0708326; w 0.211522 | z 0.0708326; w 0.211522 | exact | 1.12 |
| PlanarQuadrotor | sector | e_x 0.16044; theta 0.145879 | e_x 0.16044; theta 0.145879 | exact | 12.28 |
| PlanarQuadrotor | compose | e_x 0.160473; theta 0.145911 | e_x 0.160473; theta 0.145911 | exact | 25.03 |
| PlotterXYTracking | lmi | e[1] 0.0761963; e[2] 0.0578344; ev[1] 0.218517; ev[2] 0.220675 | e[1] 0.0761963; e[2] 0.0578344; ev[1] 0.218517; ev[2] 0.220675 | exact | 0.53 |
| QuadcopterAltitude | lmi | xi 0.606527; e_z 0.320133; e_w 0.656999 | xi 0.606527; e_z 0.320133; e_w 0.656999 | exact | 0.42 |
| Quadrotor3D | compose | e_x 0.054672; e_y 0.054671; e_z 0.040495; qx 0.024589; qy 0.02459 | e_x 0.054672; e_y 0.054671; e_z 0.040495; qx 0.024589; qy 0.02459 | exact | 138.67 |
| QuarterCarSuspension | lmi | susp_defl 0.0826664; tire_defl 0.0182529 | susp_defl 0.0826664; tire_defl 0.0182529 | exact | 0.58 |
| ReservoirCascadePoly | lmi | h1 1.47098; h2 3.20932 | h1 1.47098; h2 3.20932 | exact | 0.36 |
| ReservoirCascadePoly | polyhedral | h1 1.00019; h2 3.00047 | h1 1.00019; h2 3.00047 | exact | 9.45 |
| RollAutopilot | lmi | phi 0.0445633; p 0.187779; da 0.119268 | phi 0.0445633; p 0.187779; da 0.119268 | exact | 0.6 |
| RoomThermalPI | lmi | dTa 0.452246; dQ 4.2307 | dTa 0.452246; dQ 4.2307 | exact | 0.6 |
| SatelliteAttitudeFlexible | lmi | th_hub 0.00288576; w_hub 0.00203436; twist 0.0018752 | th_hub 0.00288576; w_hub 0.00203436; twist 0.0018752 | exact | 0.44 |
| ShipHeadingNomoto | lmi | xi 0.417174; e_psi 0.0181209; e_r 0.00193306 | xi 0.417174; e_psi 0.0181209; e_r 0.00193306 | exact | 0.48 |
| SwitchedPILeak | switched | x 0.163743; z 0.207537 | x 0.163743; z 0.207537 | exact | 0.48 |
| SwitchedTrackingFunnel | switched | xi 0.253676; e 0.121858; ev 0.180977 | xi 0.253676; e 0.121858; ev 0.180977 | exact | 1.43 |
| ThreeZoneRadiant | lmi | z1.T 1.1119; z2.T 0.858699; z3.T 1.10413 | z1.T 1.1119; z2.T 0.858699; z3.T 1.10413 | exact | 0.42 |
| TiltedThrustHeave | sector | z 0.060898; th 0.021893 | z 0.060898; th 0.021893 | exact | 1.01 |
| TrackedPolyhedral | lmi | e 0.181921; ev 0.340667 | e 0.181921; ev 0.340667 | exact | 0.32 |
| TrackedPolyhedral | polyhedral | e 0.166792; ev 0.301162 | e 0.166792; ev 0.301162 | exact | 8.41 |
| TrainCouplerForce | lmi | dv_loco 0.402583; s 0.0608143; F_c 305.22 | dv_loco 0.402583; s 0.0608143; F_c 305.22 | exact | 0.5 |
| TrainSpeedGrade | lmi | xi 12.8205; e_x 1.65895; e_v 0.547833 | xi 12.8205; e_x 1.65895; e_v 0.547833 | exact | 0.37 |
| TwinDriveShaft | lmi | a.th 0.572112; b.th 0.367978 | a.th 0.572112; b.th 0.367978 | exact | 0.39 |
| TwinPendulumHold | sector | th1 0.070403; th2 0.039379 | th1 0.070403; th2 0.039379 | exact | 0.76 |
| TwoAreaTieLineLFC | lmi | df1 0.0241075; df2 0.0272348; dPtie 0.102874 | df1 0.0241075; df2 0.0272348; dPtie 0.102874 | exact | 0.84 |
| TwoAxisTiltHeave | compose | z 0.06125; t1 0.021903; t2 0.021903 | z 0.06125; t1 0.021903; t2 0.021903 | exact | 11.67 |
| TwoAxisTiltHeave | sector | z 0.06125; t1 0.021903; t2 0.021903 | z 0.06125; t1 0.021903; t2 0.021903 | exact | 1.62 |
| TwoMassLayered | lmi | a.x 1.33087; b.x 1.01047 | a.x 1.33087; b.x 1.01047 | exact | 0.38 |
| TwoTankLevelLinearized | lmi | dh1 0.38266; dh2 0.206205; dqp 0.20372 | dh1 0.38266; dh2 0.206205; dqp 0.20372 | exact | 0.34 |
| ValveGainTwoSwitches | switched | x 0.160953; v 0.317563 | x 0.160953; v 0.317563 | exact | 0.55 |
| VentilatorPressure | lmi | e 1.79382; el 0.249814; ei 0.135743 | e 1.79382; el 0.249814; ei 0.135743 | exact | 0.39 |
| WaferStageScan | lmi | q 5.60966; qd 172.15; e 0.337105; ev 172.136; ei 0.597262 | q 5.60966; qd 172.15; e 0.337105; ev 172.136; ei 0.597262 | exact | 0.42 |
| WaterTowerPressurePI | lmi | dn 38.9889; dp 9.10521 | dn 38.9889; dp 9.10521 | exact | 0.38 |
| WebTensionControl | lmi | T 4.04488; v_f 0.0334913; xi 0.287794 | T 4.04488; v_f 0.0334913; xi 0.287794 | exact | 0.38 |
| WindTurbinePitchPI | lmi | dw 0.0761225; dtheta 3.86814 | dw 0.0761225; dtheta 3.86814 | exact | 0.44 |
