# Transcription trust and Modelica coverage

rumoca's Modelica-to-Lean step is in DynaCert's trusted base. This page collects the evidence
the spec asks for ("Transcription trust and Modelica coverage"), and the coverage measured on
third-party models. Everything here is produced by two re-runnable scripts:

| Script | Output | Package |
|---|---|---|
| `benchmarks/differential/run.py` | `benchmarks/differential/results.{json,md}` | D9 differential testing |
| `benchmarks/coverage/run.py` | `benchmarks/coverage/results.{json,md}` (third-party models) | D12 coverage |
| `benchmarks/coverage/run.py --probes` | `benchmarks/coverage/results-probes.{json,md}` (one model per construct) | evidence item 1 |
| `benchmarks/coverage/run.py --dynacert1` | `benchmarks/coverage/results-dynacert1.{json,md}` (DynaCert 1's examples) | baseline |

Run them with `/usr/bin/python3` (it has the rumoca binding); `-j` caps the parallelism (at most 4)
and every tool call has a timeout and an address-space cap. Test: `python/tests/test_differential.py`.

Tool versions (2026-11-11): rumoca 0.10.3 (`~/.cargo/bin/rumoca` and the Python binding, build
`c15dc75`) for compile and simulate; the pinned Lean-target binary
`../rumoca/lean_target/rumoca-dynacert-pinned` (rumoca 0.10.1) with the templates in
`../rumoca/rumoca-dynacert/examples/codegen/{lean_dae,sympy_dae}` for the Lean and Python
exports (as DynaCert 1's `pipeline.py` calls them); OpenModelica 1.26.1. The current rumoca cannot
run the `lean_dae` target at all: its `target.toml` uses the per-function `each = "function"` entry
that exists only on the dynacert branch. So the Lean results below are the pinned binary's, and the
compile/simulate results are 0.10.3's. A construct can therefore pass one column and fail the other
for version reasons. The repros say which binary each failure was seen on.

## Status of the evidence items

| # | Item | Status |
|---|---|---|
| 1 | Written list of constructs transcribed and rejected | Below, backed by 28 probe models (`benchmarks/coverage/probes/`) and the lean_dae template's fail-closed list |
| 2 | Differential testing, largest deviation per variable | Done for DynaCert 1's examples: 97 models, 937 variables |
| 3 | Crosscheck of the Lean and Python views from one compilation | Out of scope here. A cheap version: both views come from one DAE, so compare the residuals the sympy view evaluates against the equations the Lean file states, at random points. Not done. |
| 4 | Prelude check (pinned hash) | Not this package (DynaCert 1 `sync_rumoca` already compares `Rumoca/Prelude.lean` byte for byte) |
| 5 | Model.lean beside its Modelica source | Paper |

## 1. Constructs: transcribed and rejected

"Lean" is the pinned binary's `lean_dae` export, which fails closed with an
`unsupported-feature:lean-dae-*` render error. The `sympy_dae` export succeeds or fails on exactly the same models as `lean_dae`, in every
probe, candidate and DynaCert 1 run here (150 models). "Sim" is rumoca 0.10.3. Each row is a
probe in `benchmarks/coverage/probes/` unless it names another model.

### Transcribed (Lean export succeeds)

| Construct | Lean form (lean_dae README) | Probe / evidence |
|---|---|---|
| Continuous states, algebraics, parameters, inputs; `start`/`fixed` | `structure Params/Inputs/States/Algebraics`, `Initial` | every DynaCert 1 model |
| Equations (residual form), implicit `J*der(w) = …` | `Equations t p u x dx y` | QuadrotorTracking, Quadrotor3D |
| Arrays, `Fin n → ℝ`, matrices, `A*x`, `transpose`, `cross`, `sum`, `fill`, `.^`, literal slices `v[a:b]`, `x*x` (dot) | `Rumoca.slice`, `fun ι => v ι ^ n`, `*ᵥ`, `⬝ᵥ` | `Arrays` |
| `for` equations | `∀ i : Fin n` | `ForLoopIf`, QuadrotorFullStack.Mixer |
| Pure Modelica functions with algorithm sections: locals, `if` statements, `for` loops carrying one value, element assignment | one `noncomputable def` per function in `Rumoca/Fn/<path>.lean` | `FnAlgorithm`, `LieGroupsAttitude` (LieGroups SO3/SE23 log, exp, kinematics), `GeodesyTrack` |
| `if` expressions, `noEvent(if …)`, `if noEvent(c) then …`, `min`/`max` | exact (non-smooth) real functions; `noEvent`/`smooth` erased | `IfExpr`, `NoEventIf`, `IfNoEventCond`, `MaxExpr`, `NoEventMax`, DynaCert 1 switching examples |
| `replaceable` / `redeclare` / `constrainedby` | resolved in flattening | `Redecl`, QuadrotorFullStack.ClosedLoopPIDHover |
| Records of Reals (parameters and variables) | flattened to fields | `Rec`, `RecVar` |
| Physical connectors (potential/flow), `connect` | connection equations | `Conn`, DynaCert 1 TwoAreaTieLineLFC, WaterTowerPressurePI |

### Rejected with a message

| Construct | Spec target | Message (pinned lean_dae) | Probe / seen on |
|---|---|---|---|
| `when`, `reinit`, `pre` | No | `lean-dae-events` | `WhenReinit`, BouncingBallEvents |
| `sample`, clocked partitions | No | `unsupported-feature:clocks` | `WhenSample`, CogniPilot LogLinearController, Cubs2 |
| Time events (`if time > t0`) | No | `lean-dae-events` | `TimeEvent`, QuadrotorFullStack.Maneuver |
| `delay` | No | `unsupported-feature:runtime_events` | `Delay` |
| `assert`, even on parameters only | Decide | `lean-dae-events` (the message does not mention the assert) | `AssertParam`, `AssertState`, CogniPilot Templates (assert on `RigidBody.validParameters`), MSL ChuaCircuit, DCPM_Start |
| External (C) functions, tables | No | `unsupported-feature:external_functions` | `Ext`; MSL CoupledClutches (CombiTable1D; simulation fails too) |
| Initial equations | (not in the table) | `unsupported-feature:initialization` | `InitialEquation`, MSL PID_Controller, TwoMasses |
| Boolean parameters (structural flags too) | (not in the table) | `lean-dae-scalar:boolean`, `lean-dae-role:discrete_value` | `BoolParam`, MSL First, SignConvention, DoublePendulum, CogniPilot Rdd2.Plant |
| Integer parameters (array sizes too) | (not in the table) | `lean-dae-scalar:integer` | `IntPar` |
| Enumerations | (not in the table) | `lean-dae-scalar:enumeration` | `Enum` |
| Functions with several outputs | Yes (functions) | `lean-dae-multiple-outputs` | `MultiOut` |
| Functions returning a record | Decide (records) | `lean-dae-expression:field` | `RecFn` |
| Matrix concatenation `[a, b; c, d]` | Yes (arrays) | `lean-dae-array-builtin:promoted_cat1` | `MatrixConcat`, CogniPilot RigidBody (all three examples) |
| `while` loops in functions | Yes (functions) | `[ED019] … function loop reduction` / `function loop domain` (0.10.3 compile) | repro `WhileLoopFunction`, MSL Filter |
| Function `if` whose branches define the output differently | Yes (functions) | `[ED019] … function conditional … without a definition on some branch` | repro `FunctionBranchUnassigned`, CogniPilot LLBS.so3Log |
| `der(expression)` | (not in the table) | `[ED019] … derivative expression` (compile, both versions) | `DerOfExpr` |
| Stream connectors / Modelica.Media | No | pinned: `[EI012] cannot instantiate partial class Medium.BaseProperties`; 0.10.3 simulate: assert failure in a Media function at constant evaluation | MSL Fluid HeatingSystem |
| Integer array literal promoted to Real | (bug) | `[ED020] … expected Real, found Integer` | repro `IntegerArrayPromotion` |

The lean_dae template also lists, without a probe here: slices with non-literal bounds or on
matrices, dynamic subscripts, array-valued builtins other than
transpose/cross/skew/sum/zeros/identity/fill, and loops carrying several values.

## 2. Differential testing (rumoca vs OpenModelica)

Every DynaCert 1 example (`../dynacert/examples/**/*.mo`) is used: 92 files, 97 models (the
`QuadrotorFullStack` package gives four: ClosedLoopHover, ClosedLoopPIDHover, Maneuver,
ManeuverPID). Each model goes through a generated wrapper, `DiffWrap_M`. It binds every scalar
input to `0.1*sin(w*time + phi)`, with w and phi fixed per input index, and the same text goes to
both tools. The run uses the model's `experiment(StopTime)` or `__Dynacert(horizon)`, else 10 s.
Tolerances are rtol 1e-8 and atol 1e-10 in rumoca, and `tolerance=1e-8` with DASSL in omc. Both
trajectories go onto a 501-point grid, and every common variable (states and algebraics) is
compared. The relative deviation is `max|Δ| / max(peak|x_omc|, 1e-3)`. A model is flagged above
1e-3, and a flagged model is re-run at rtol 1e-10 to tell solver error from a transcription suspect.

Result (`benchmarks/differential/results.md`):

- **93 models compared, 937 variables: 92 agree, 1 flagged, 0 transcription suspects.** The median
  worst relative deviation per model is 1.5e-6.
- Largest deviations:

  | Model | Variable | Rel. deviation | Abs. deviation |
  |---|---|---|---|
  | SatelliteAttitudeFlexible | `tau_f` | 2.0e-3 | 1.5e-5 |
  | TrainCouplerForce | `F_c` | 8.8e-4 | 8.1e-5 |
  | HardDiskTrackFollow | `qd` | 1.9e-4 | 1.9e-7 |
  | DynamicPositioningSurge | `xi` | 7.5e-5 | 7.5e-8 |

  TrainCouplerForce's 8.1e-5 is also the largest absolute deviation.
- SatelliteAttitudeFlexible is the flagged model. Its states are of order 1e-5, so omc's DASSL
  tolerance of 1e-8, which acts as an absolute tolerance too, is about 1e-3 relative. At rtol 1e-10
  the deviation drops to 5e-5. A tolerance sweep against omc at 1e-10 shows rumoca is the more
  accurate of the two at equal tolerance.
- The events model BouncingBallEvents (`when`/`reinit`) agrees to 7e-7.
- **4 failures, all rumoca, all QuadrotorFullStack**: `EL005 invalid Solve IR contract: pure-call
  argument or slot interface is invalid`. The cause is `sum(LieGroups.SO3.Quat.log_map(…).^2)`
  in `ClosedLoop.att_err`, reduced to repro `ArrayFnElemPow` (`.^` on an array-valued function
  call). OpenModelica simulates all four. The Lean export of the two hover models is unaffected
  (`results-dynacert1.md`: pinned Lean export 94/97, the three misses being BouncingBallEvents
  and the two Maneuver models, by design).
- Harness workaround: rumoca 0.10.3 does not resolve a library function (`LieGroups.*`) called
  by a class in a second root file (repro `LibFnFromSecondFile`). So the wrapper is written into
  one file with the model's source.

## 3. Coverage on third-party models

The candidates come from three places:

- **CogniPilot `modelica_models`, public repo** (`../modelica_models`, 62ea9f9): RigidBody
  examples, `LieGroup.SO3.Quaternion`, and harness models calling LieGroups and Geodesy
  (`benchmarks/coverage/harness/`).
- **CogniPilot full tree** (`../backstepping/cognipilot/modelica_models_W`, a snapshot of the rdd2
  models, efc2300, 2026-10-21): this is where `Vehicles.Templates.QuadrotorPlant` and
  `Vehicles.Rdd2.LogLinearController` live (the public repo has no Vehicles). It also has the
  Tests package.
- **MSL 4.1.0**, rumoca's own test copy (`../rumoca/rumoca/target/msl/…`). OpenModelica's 4.0.0
  copy has a ModelicaServices that calls OpenModelica builtins, which rumoca does not resolve.

The Buildings library is not on this machine.

Stages: compile (`--emit dae-json`); simulate (`rumoca sim`, with a wrapper binding top-level
inputs to 0); Lean and sympy export (pinned binary); and `omc checkModel` as a validity
reference. omc checks all 25 successfully.

| Model | Compile | Simulate | Lean | Construct that blocks Lean |
|---|---|---|---|---|
| CP RigidBody.Examples.QuadrotorSIL / RoverPlant / FixedWingPlant | yes | yes | no | matrix concatenation `[ ; ]` in `RigidBody6DOF.J` |
| CP LieGroup.SO3.Quaternion | yes | yes | **yes** | |
| CP LieGroups harness (SO3/SE23 log, exp, kinematics, to_DCM) | yes | yes | **yes** | |
| CP Geodesy harness | yes | yes | **yes** | |
| CP Vehicles.Templates.QuadrotorPlant, FixedWingPlant | yes | yes | no | `assert(RigidBody.validParameters(…))` (reported as "events") |
| CP Vehicles.Rdd2.LogLinearController | yes | yes | no | clocks: `when sample(0, samplePeriod)` in Control.Multirotor.LogLinear |
| CP Vehicles.Rdd2.Plant | yes | yes | no | Boolean field of an Avionics record (discrete value) |
| CP Vehicles.Rdd2.WaypointVehicleSystem | yes | yes | no | function `if` branch leaves the output undefined (LLBS.so3Log), pinned binary only |
| CP Vehicles.Cubs2.ClosedLoopVehicle | yes | yes | no | clocks (`sample`) |
| CP Tests.LieGroupsTests, GeodesyTests | yes | yes | no | `assert` |
| CP Tests.LogLinearTests | yes | yes | no | clocks |
| MSL Blocks.Examples.PID_Controller | yes | yes | no | initial equations (it also has an enumeration parameter, `controllerType`) |
| MSL Blocks.Examples.Filter | **no** | — | no | `while` loop in a function (`normalizationFactor.findInterval`) |
| MSL Rotational.Examples.First | yes | yes | no | Boolean parameters (`useSupport`) |
| MSL Rotational.Examples.CoupledClutches | yes | **no** (external CombiTable1D) | no | when/pre and discrete equations; external tables |
| MSL Translational.Examples.SignConvention | yes | yes | no | Boolean parameters |
| MSL Analog.Examples.ChuaCircuit | yes | yes | no | `assert` (plus Boolean parameters) |
| MSL Machines.Examples.DCMachines.DCPM_Start | yes | yes | no | `assert`, Boolean and Integer parameters |
| MSL HeatTransfer.Examples.TwoMasses | yes | yes | no | initial equations |
| MSL MultiBody.Examples.Elementary.DoublePendulum | yes | yes | no | Boolean parameters (38), Strings, assert |
| MSL Fluid.Examples.HeatingSystem | yes | **no** (assert in a Media function at constant evaluation) | no | replaceable Medium package / stream connectors |

**Summary: 25 candidates. 24 compile, 22 simulate, and 3 export to Lean** (all three CogniPilot
function libraries). No CogniPilot vehicle model or MSL example reaches Lean.

The constructs blocking Lean, by number of candidates:

1. `assert`: 6. The message says "events".
2. Boolean, Integer or enumeration parameters and discrete values: 5, and present in nearly every
   MSL model behind its first error.
3. Clocks (`when sample`): 3.
4. Matrix concatenation `[ ; ]`: 3, all from the same RigidBody6DOF.
5. Initial equations: 2.

Then one each: while loops; function branches that leave the output undefined; Media and stream
connectors; external tables.

Implications for reachable certificates:

- Folding structural Boolean/Integer parameters and having a policy for parameter `assert`s
  (the spec's "Decide" row) would unblock most of what is listed. The CogniPilot templates'
  assert is on parameters only, so it could become a hypothesis.
- RigidBody needs only `[a, b; c, d]` lowered like `{{a, b}, {c, d}}`.
- The clocked controllers (LogLinearController, Cubs2) are out of v1 by design ("when, sample,
  clocks: No").

## 4. Repros for upstream (`benchmarks/coverage/repros/`)

| Repro | Binary | Failure |
|---|---|---|
| `LibFnFromSecondFile/` (`repro.sh`) | 0.10.3 compile (0.10.1 fine) | `ER002 unresolved function call 'Lib.twice'` when the caller sits in a `--source-root` file and the main file does not name `Lib`; a regression |
| `ArrayFnElemPow.mo` | 0.10.3 sim | `EL005 invalid Solve IR contract: pure-call argument …` for `f(x).^2` with array-valued `f`; breaks QuadrotorFullStack simulation |
| `DerOfExpression.mo` | 0.10.3 and 0.10.1 compile | `ED019 derivative expression`; OpenModelica accepts it |
| `WhileLoopFunction.mo` | 0.10.3 compile, 0.10.1 Lean | `ED019` while loop without a static bound; blocks MSL Filter |
| `FunctionBranchUnassigned.mo` | 0.10.1 Lean (0.10.3 simulates) | `ED019 function conditional … without a definition on some branch` |
| `AssertRejectedAsEvent.mo` | 0.10.1 Lean | parameter-only assert rejected as `lean-dae-events`; misleading message |
| `BooleanParameterRejected.mo` | 0.10.1 Lean | `lean-dae-scalar:boolean` for a structural flag (Integer: `probes/IntPar.mo`) |
| `MatrixConcatLean.mo` | 0.10.1 Lean | `lean-dae-array-builtin:promoted_cat1` |
| `IntegerArrayPromotion.mo` | 0.10.1 Lean | `ED020 expected Real, found Integer` for `cross(x, {0, 0, 1})` |

Not reduced further: MSL HeatingSystem's simulate failure, `EL005 constant call of
Modelica.Media.Water.StandardWater.specificHeatCapacityCp cannot be evaluated: function assertion
failed: bpro__cv is used without a value`. Rerun it with
`run.py --only MSL.HeatingSystem`.

Other observations:

- rumoca scans the directory of the main file. A stray `.mo` file next to it with a duplicate
  class name gives `Duplicate class … with non-identical definition`, which is why both harnesses
  write wrappers into fresh directories.
- `rumoca compile --emit dae-mo` fails on enumeration parameters
  (`unsupported-feature:dae-modelica-scalar:enumeration`, MSL PID_Controller) while `dae-json`
  and simulation work.
