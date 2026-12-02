# Validation (D4)

Validators simulate the plant inside the spec's assumption sets and look for the most extreme
value of each guarantee's `y`. That value is achieved by a simulated run, so it is the upper
end of the margin interval (`dynacert.verdict`):

    (L - b)/s  <=  m*  <=  (L - a)/s        b: kept certified bound, a: worst run found

Simulation is evidence about tightness. It never certifies anything. Code:
`python/dynacert/validate/`. Tests: `python/tests/test_validate.py`.

## API

```python
from dynacert.validate import run
ev = run(problem, kept={"REQ-12": Fraction(9, 10)}, n=200, seed=0, T=None, budget_s=60,
         methods=("montecarlo", "falsify"))      # -> {guarantee id: Evidence}
```

`problem` needs `.model` (a `dynacert.model.Model`) and `.spec` (a `dynacert.spec.sets.Spec`).
It may also have `.source` and `.plant_class`, which default to `spec.source` and
`spec.plant_class`. It may have `.expressions` too, mapping a guarantee target that is not a
model variable to a sympy expression in model symbols. Extra keywords:

| Keyword | Meaning |
|---|---|
| `backend` | `"rumoca"`, `"sympy"` or `"auto"` (rumoca when its binding and the plant source are present) |
| `out_dir` | where counterexamples go |
| `runs_dir`, `samples` | where the first `samples` Monte Carlo runs go, as `sample_<k>.csv` (read by the report) |
| `segments` | number of piecewise-constant segments on [0, T] (Monte Carlo 40, falsification 60) |
| `beta` | 1 − confidence for the scenario statements (default 1e-6) |

`out_dir` and `runs_dir` default to the spec's certificate directory,
`<checkout>/certs/Certs/<spec model>/counterexamples/` and `.../runs/`, when the spec source is
inside a DynaCert 2 checkout. Otherwise counterexamples go to a new temporary directory and no
sample runs are written.

`Evidence` fields:

| Field | Meaning |
|---|---|
| `worst` | the most extreme value found: sup \|y\| for `Bound`, sup y for `Upper`, inf y for `Lower` |
| `runs` | number of simulations behind `worst` |
| `method` | what found `worst`, e.g. `montecarlo` or `falsify/adjoint/switch` |
| `seconds` | wall-clock time |
| `counterexample` | path of the MA-HS-CSV file, or `None` |
| `margin` | the `Margin` interval, with `.verdict` |
| `bound`, `bound_source` | the kept bound used and the method that produced it |
| `T`, `horizon` | the simulated horizon and how it was chosen |
| `complete` | `False` when a budget stopped a method |
| `exceeds_bound` | `True` when a run went past the kept bound |
| `probability` | the Monte Carlo statements |
| `methods` | per method: worst, runs, seconds, candidates, notes |
| `notes` | free-text notes |

## The rules, and where each is enforced

| Rule (spec, "Validation and verdicts") | Implementation |
|---|---|
| Sample only inside the assumption sets | `space.ScenarioSpace` builds every scenario coordinate from an assumption block, and nothing else. `admissible()` re-checks a scenario and `project()` maps a search point back into the sets |
| Simulate over the spec's horizon | `space.horizon`: the caller's `T`, else `spec.horizon`, else `DEFAULT_T` |
| Compare against the kept, tightest bound | `kept[gid]` may be a number, a list, or `{method: bound}`. `tightest` picks the smallest (largest for `Lower`) |
| Read the same spec as the prover | Only `problem.spec` is read |

For a spec that claims every T, `DEFAULT_T = 10` is simulated. That is a documented default, and
every `Evidence.horizon` says so.

### Sets → scenario coordinates

| Assumption | Sampled as |
|---|---|
| `Interval` | a constant: at an endpoint with probability `p_vertex`, else uniform |
| `Box` | a start value per component, drawn the same way, set through a `start` modifier in the rumoca harness |
| `PeakBounded` | per component, a piecewise-constant signal in [−b, b]: bang-bang with probability `p_bang`, else uniform; held over 1, 2, 4 or 8 segments |
| `VaryingInterval` | the same, in [min, max] |
| `BallBounded` | a piecewise-constant vector: on the sphere (bang), or uniform in the ball |
| `Reference` | the free top derivative is a sum of sinusoids, and the lower derivatives are integrated from `start` |
| `ReferenceEnvelope` | the free derivative is scaled down until every derivative is within its bound |

A `Reference` without an envelope is an unbounded set. Its amplitude distribution is a test
distribution only.

Targets are model variable names (`c`, `d[2]`, `z1.T`), with or without the plant-instance prefix
(`plant.c`). An array name in a block (`d`) means all of its elements.

## Methods

**Monte Carlo** (`montecarlo.py`) samples `n` i.i.d. scenarios from μ. With no failures, it
reports `P(extremity > achieved) <= ε` at confidence 1 − β (`Dynacert.Prob.scenario_bound`). If
no sample goes past the kept bound, it also reports `P(extremity > b) <= ε`
(`Dynacert.Prob.zero_failure_bound`). Both statements are about μ and the simulator.

**Falsification** (`falsify.py`) runs these strategies in order, each seeded by the last:

1. **Adjoint** (`worstcase.py`). Bang-bang levels and switching times from λ̇ = −Aᵀλ on the sympy
   export. Boxed start values go to the vertex `sign λ(0)`. All Jacobians take `t`. The scan also
   starts from one random admissible scenario.
2. **Collocation** (`collocation.py`). CasADi + IPOPT on rumoca's CasADi export of a scalar
   wrapper. Interval parameters and boxed starts are decision variables. IPOPT is capped by
   `max_wall_time`.
3. **Cross-entropy**. Signs for box signals, clipped Gaussians for everything else.

Every candidate is re-simulated with the reporting backend.

**Backends** (`sim.py`):

- `rumoca` runs rumoca's native solver on a generated harness. The binding has no time-varying
  inputs, so the harness uses `if time < e_k` chains. For a front-end `Problem`
  (`dynacert.frontend.load`), the harness is a renamed copy of the flat problem model
  (`problem.text`): its inputs become variables bound by the harness equations, and boxed starts
  and interval array parameters are rewritten in its declarations. Quoted identifiers
  (`'plant.x'`) are renamed to plain ones (`q_plant_x`) to work around rumoca issues 7–8 below.
  A problem without a flat problem model is wrapped as `sys` instead. Each simulation is capped at 10 s. On
  failure or timeout the same scenario is re-solved with `rk-like`, and after a timeout `rk-like`
  is used for the rest of the call.
- `sympy` runs RK4 on the explicit ODE from the sympy export. Inputs are held over each substep,
  and steps are cut at switching times. Lambdified with the `math` module and CSE.

**Budgets**: `budget_s` caps the whole call. Monte Carlo gets 35% when falsification also runs.
The rest is shared out evenly across guarantees. Each method stops with its best value so far,
and the Evidence is marked `complete=False` with a "partial result" note.

## Counterexamples: MA-HS-CSV

The format is the Modelica Association's hybrid-signal CSV (github.com/modelica/MA-HS-CSV, a
beta for public comment), which builds on RFC 4180:

- The header row holds unique column names, with `time` first.
- Fields are separated by commas. A field with a space, comma, quote or line break is
  double-quoted, and an embedded quote is doubled.
- Time is non-strictly increasing. An event is two rows with the same time, holding the values
  before and after.
- Float64 values are written as XML Schema `double` (`INF`, `-INF`, `NaN`), with `repr` so they
  read back bit-identically.

`mahscsv.write_run` writes one scalar column per input, state and guarantee output, where
`<guarantee name>.u` is the column the report looks for. The scenario's piecewise-constant
inputs are written exactly, with an event row pair at every switch. A JSON sidecar
(`<stem>.json`) holds the spec, guarantee, limit, kept bound, horizon, method, backend,
parameters, start values and the scenario.

`validate.replay(problem, csv)` re-simulates from the file and sidecar alone. The test checks
that it reproduces the worst value to a relative error of 1e-9. A file is written when a run
violates the guarantee (upper end of the margin < 0), or when a run goes past the kept bound,
which means the simulator disagrees with the theorem.

## DynaCert 1 defects 7–12

| # | Defect | Status in D4 | Regression test |
|---|---|---|---|
| 7 | Initial boxes not sampled (`OvenWarmStartFunnel`) | Fixed by design: Box is a scenario coordinate. Monte Carlo reaches \|T(0)\| = 2, and the adjoint finds the box vertex | `test_defect7_initial_box_sampled` |
| 8 | T = 10 by default, horizon ignored (`RobotArmSwingFunnel`) | Fixed: the peak on [0, 2] is 0.0056, and "every T" is a documented default | `test_defect8_spec_horizon` |
| 9 | Compared with the lmi bound, not the tightest kept bound (`ThreeZoneRadiant`) | Fixed: tightest per guarantee, whichever method produced it. A run past it is flagged and exported | `test_defect9_tightest_kept_bound` |
| 10 | Collocation failed on array disturbances (`GimbalThreeAxis`, `QuaternionAttitudeReport`) | Worked around: collocation uses a wrapper with one scalar `input Real u_k` per input component. The rumoca bug is still open (below) | `test_defect10_collocation_array_inputs` |
| 11 | sympy simulator failed on explicit `time` (`RobotArmSwingFunnel`) | Fixed: every compiled function takes `t`, and the adjoint now applies to time-varying models | `test_defect11_explicit_time` |
| 12 | Did not finish (`GeoServicerTracking`, `ValveGainTwoSwitches`) | Diagnosed (below). Every method honours a wall-clock budget and reports a partial result | `test_defect12_budget_partial_result` |

### Defect 12, diagnosis

**`ValveGainTwoSwitches`.** For a constant disturbance with kLow·band < \|d\| < kHigh·band
(0.4 < \|d\| < 0.6, inside the bound 0.5), there is no equilibrium. Above the band the net force
points inward, and below it points outward, so x is driven onto \|x\| = band and slides there.
rumoca's default and bdf solvers stall in the resulting chattering (Zeno events) and never
return. `rk-like` returns in 0.1 s.

DynaCert 1 had no per-simulation timeout. It also ran about 1375 Monte Carlo runs (ε = 1/100,
β = 1e-6) and a 200-segment harness. It lambdified `Piecewise` with `numpy.select`, about 0.65 s
per sympy run; it is now 0.09 s.

The spec's solution notion excludes sliding motions, but this model has them inside its
disturbance set. That is worth checking against the switched certificate's claim.

**`GeoServicerTracking`.** Every guarantee is a norm (`sqrt(e·e)`) that is identically 0 on the
nominal trajectory, where the servicer equals the reference. The gradient of the norm there is
NaN, so the adjoint got no information and IPOPT hit invalid numbers or ran long. The model also
has 30 states, so a sympy run costs about 0.2 s.

Fixes:

- NaN sensitivities are zeroed.
- The adjoint scan also starts from a random admissible scenario. It now finds 8.7e-4 for
  `pos_err`; cross-entropy alone found 4.7e-4.
- IPOPT is capped by `max_wall_time`.
- Jacobians are compiled once per call.

`att_err` is identically 0 because the disturbance enters only the translational dynamics, so 0
is its true worst case.

## Open, and rumoca binding requests

1. `Model.to_casadi()` on a model with `input Real d[3]` gives `rhs` a 1×1 `u`, and lists the
   input as a JSON object. Array parameters have empty `parameter_names`:
   `rumoca.Session(roots=[f]).load(f, model="GimbalThreeAxis").to_casadi()` gives
   `rhs:(t,x[6],u,p[12])` and `parameter_names == [''] * 12`. The scalar wrapper works around
   both.
2. `Model.simulate(inputs=...)` raises "time-varying inputs= are a fast-follower (roadmap §8)".
   With it, the harness could go, and inputs would not become time events.
3. The default and bdf solvers stall on sliding motions. Repro:

   ```modelica
   model ValveRepro
     Real x(start = 0, fixed = true);
     Real v(start = 0, fixed = true);
   equation
     der(x) = v;
     der(v) = -(if abs(x) > 0.1 then 6.0 else 4.0)*x - (if v > 0 then 3.0 else 4.0)*v + 0.5;
   end ValveRepro;
   ```

   `simulate((0, 10), dt=0.01)` times out (with `max_wall_seconds=10`), while
   `solver="rk-like"` finishes in 0.15 s. A chattering or Zeno detector that reports the time
   and condition would make this diagnosable.
4. The CasADi target rejects models with `if` conditions ("unsupported-feature:events"), so
   collocation does not run on switching models. Falsification there uses the adjoint and
   cross-entropy.
5. "Crosscheck of rumoca's native solver against the Python export on N scenarios" (a carried-
   over tool) is not exposed as an API yet. Both backends simulate the same `Scenario`, so it
   is a short loop. The tests check agreement on `RobotArmSwingFunnel` and the smoke runs on all
   seven repro models.
6. Targets are model variable names, optionally prefixed by the plant instance. The front end
   exposes each guarantee's `u` as a model variable (`e.u`), and that is what is used.
7. Quoted names from outside a class: `C sys('plant.x'(start = p))` fails with "unknown
   modifier `'plant.x'`". `simulate(start={"sys.'plant.x'": 0.1})` is accepted but ignored:
   x(0) stays at its declared start. Unquoted names (`sys.T`) work.
8. casadi-ode with quoted names writes `STATE_NAMES = [''plant.x'', ...]` into the generated
   Python (a SyntaxError).
9. The default solver sometimes fails an internal check on a smooth model, ClosedLoopTracking's
   harness: "accepted-interval left endpoint sampler state 2 is -0.2352…, but the checked point
   carries -0.2354…; the disagreement exceeds 0.000001". rk-like solves the same scenario.
