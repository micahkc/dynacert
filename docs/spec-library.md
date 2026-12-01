# The DynaCert spec library (`modelica/DynaCert`, version 0.1.0)

A spec is an ordinary Modelica model. It instantiates the plant unmodified, states
assumptions with `DynaCert.Assume` blocks and guarantees with `DynaCert.Guarantee` blocks
(keyword pair Assume/Guarantee, decision 6). Each block class has one fixed meaning in the
claim. The library is a single file, `modelica/DynaCert/package.mo`, with
`annotation(version = "0.1.0")`. It has no dependencies (no MSL).

```modelica
model ClosedLoopEnvelope "Assumptions for ClosedLoop"
  DynaCert.Assume.Interval c(nominal = 0.2, min = 0.1, max = 0.3);
  DynaCert.Assume.Box x0(nominal = {0, 0}, min = {-0.1, -0.1}, max = {0.1, 0.1});
  DynaCert.Assume.PeakBounded d(bound = 1.0);
  DynaCert.Assume.Reference ref(order = 2, start = 0);
  ClosedLoop plant(c = c.value, x(start = x0.value[1]), v(start = x0.value[2]));
equation
  plant.d = d.y;
  plant.x_ref = ref.y[1];  plant.v_ref = ref.y[2];  plant.a_ref = ref.y[3];
end ClosedLoopEnvelope;

model ClosedLoopTracking "Guarantees under that envelope"
  extends ClosedLoopEnvelope;
  DynaCert.Guarantee.Bound e(limit = 1.0, id = "REQ-12");
equation
  e.u = plant.x - ref.y[1];
end ClosedLoopTracking;
```

(`examples/ClosedLoop/`.) The spec text writes `connect(d.y, plant.d)`. That is valid Modelica
only when `plant.d` is a connector (`RealInput`). DynaCert 1's `ClosedLoop` declares
`input Real d`, so OpenModelica rejects the connect. The example uses the equivalent equation.
The reader accepts both forms.

## Blocks

Each row lists the parameters and the interface variable. Every block's interface
variable and internals are `final`. Interface variables use the connectors
`DynaCert.Interfaces.RealOutput` and `RealInput`, so they also connect to MSL-style plants.

| Block | Parameters (default) | Interface | Meaning in the claim |
|---|---|---|---|
| `Assume.Interval` | `min`, `max`, `nominal = (min+max)/2`, `at = Types.Value.Nominal`, `distribution = Uniform` | `final parameter Real value` | for every constant value in [min, max] |
| `Assume.VaryingInterval` | `min`, `max`, `signal = Types.Signal.Nominal`, `freqHz = 1`, `startTime = 0`, `distribution` | `RealOutput y` | for every measurable signal staying in [min, max] |
| `Assume.Box` | `min[:]`, `max[size(min,1)]`, `nominal[..] = (min+max)/2`, `at`, `distribution` | `final parameter Real value[size(min,1)]` | x(0) in the box, per component |
| `Assume.PeakBounded` | `bound` (scalar), `signal`, `freqHz = 1`, `startTime = 0`, `distribution` | `RealOutput y` (scalar) | \|d(t)\| <= bound for all t (L-infinity). Per component: an array of blocks, `PeakBounded d[3](bound = {..})` |
| `Assume.BallBounded` | `n = 1` (Integer), `radius`, `signal`, `freqHz`, `startTime`, `distribution` | `RealOutput y[n]` | \|\|d(t)\|\|_2 <= radius for all t |
| `Assume.Reference` | `order = 2` (Integer), `start = 0`, `derStart[order-1] = zeros`, `signal`, `amplitude = 1`, `freqHz = 0.1`, `startTime = 0` | `RealOutput y[order+1]` | r continuous; y[k+1] is the derivative of y[k]; r(0) = start, r^(k)(0) = derStart[k]; y[order+1] is free (measurable) |
| `Assume.ReferenceEnvelope` | `bounds[:]` | `RealInput u[size(bounds,1)]`; `connect(ref.y, env.u)` | \|r^(k)(t)\| <= bounds[k+1] |
| `Guarantee.Bound` | `limit`, `id` (String) | `RealInput u` | \|u(t)\| <= limit on [0, T) |
| `Guarantee.Upper` | `limit`, `id` | `RealInput u` | u(t) <= limit |
| `Guarantee.Lower` | `limit`, `id` | `RealInput u` | u(t) >= limit |
| `DynaCert.Horizon` | `T` | `final parameter Real value = T` | the claim holds on [0, T] only |

Notes:

* `derStart` (initial derivatives of the reference) is an addition to the draft semantics
  table, which says only r(0) = start. DynaCert 1 models fix `v_ref(0)`. The default 0 means
  "starts at rest".
* Bind constants (`Interval.value`, `Box.value`) to plant parameters and start values, and
  signals (`y`) to plant inputs. Set a guarantee's `u` with an equation (`e.u = <expr>`), a
  binding, or `connect`.
* `min`/`max` *attributes* (`Real x(min = 0)`) are Modelica validity limits. They are never
  read as assumptions. The parameters `min`/`max` of the blocks above are the assumptions.
* Uncertainty enters only where the plant exposes it: an input, a parameter, or a start value.
* Without a `Horizon` block, the horizon is every T (`Spec.horizon = None`).

## Simulation behaviour

So that a spec runs in any Modelica tool, each assumption block outputs a definite value.
None of these choices changes the meaning.

* `Types.Value at` (Interval, Box): `Nominal` (default), `Min`, `Max`.
* `Types.Signal signal` (signal blocks): `Nominal` gives the midpoint of the interval, or 0
  (PeakBounded, BallBounded). `Step` jumps to the bound at `startTime`. `Sine` has an
  amplitude equal to the bound. `Square` alternates between the bounds. BallBounded uses
  amplitude radius/sqrt(n) per component, with phases spread over the components, so its
  output stays inside the ball. Reference: the test signal drives the last output
  y[order+1] with amplitude `amplitude`, and an integrator chain started at
  (start, derStart) gives the lower outputs, so the chain relation holds exactly.
* Guarantees and ReferenceEnvelope output `margin` (>= 0 while the bound holds) as a
  simulation aid.
* `Types.Distribution distribution` (`Uniform`, `Vertices`, `Normal`): the sampling law for
  Monte Carlo (untrusted; `Spec.sampling`).

`DynaCert.Examples.*Test` has one test model per block. They and `ClosedLoopTracking`
simulate in rumoca 0.10.3 (CLI `rumoca sim`, and the Python binding) and in OpenModelica 1.26.1
(`python/tests/test_spec_library.py`).

## Recognition

By class provenance (decision 5): a component is a spec block exactly when its class is one of
`DynaCert.Assume.*`, `DynaCert.Guarantee.*` or `DynaCert.Horizon` of this library. There are no
annotations. A spec may modify a block's parameters only (R4): extending a block, aliasing it
(`block B = DynaCert.Assume.Interval(...)`), redeclaring an element, or modifying anything
that is not a parameter is rejected with a message saying so. The blocks' interface variables
and internals are `final`, so rumoca itself rejects modifying them.

rumoca exports each component's class of origin (`Model.provenance()`,
docs/rumoca-dynacert-v2.md). `dynacert.claim.provenance` accepts a record exactly when
`class_name` is one of the library's block classes, it comes from the DynaCert library
package (`top_package`, `class_file`), `modified_class` is false (no `extends`, `redeclared`,
`redeclare_modifiers`, `class_overrides`) and every modifier names a parameter of the block. A
component whose class extends or replaces a DynaCert block is rejected. The record says which
recognizer ran (`spec.reader`: `dynacert.claim (rumoca provenance)`).

## Reader: `dynacert.spec.read.load(path, model=None, roots=()) -> Spec`

`model` defaults to the last class in the file. The source roots are the library
(`DYNACERT_LIBRARY` overrides it), `roots`, and every other `.mo` file in the spec's
directory. The reader compiles once with the rumoca Python binding, which gives the DAE
dict and `render("flat-modelica")`. It parses the flat Modelica and evaluates block parameters
exactly as Fractions (`0.1` gives 1/10). It then resolves targets:

* An output bound by a binding (`plant.c = c.value`), a start value
  (`plant.x(start = x0.value[1])`, also whole arrays), or an alias equation (`plant.d = d.y`,
  flattened `connect`, array bindings `w = w.y`) has the plant-side name as its target:
  `plant.c`, `plant.x`, `plant.d`, `plant.w[1]`.
* An output used in any other way (`plant.u = 2*u.y`) is its own target (`u.y`).
* A guarantee whose input is an alias of a plant variable (`connect(plant.ev, ev.u)`) has
  that variable as its target (`plant.ev`). Otherwise the target is the input's name
  (`e.u`), and `Spec.expressions["e.u"]` holds the expression in plant-side names
  (`"plant.x - plant.x_ref"`).
* `Spec.plant` is the top-level non-block component with the most variables. `plant_class`
  is the class around its declarations. `library_version` is the library's `annotation(version = ...)`.
* Arrays of block instances (`d[2]`) form one PeakBounded set. Box elements must each be bound
  to a start value. Inconsistent specs raise `SpecError`.

Additions to `sets.Spec` (additive): `sampling: {assumption: law}` and `expressions`.

## Front end: `dynacert.frontend.load(path, model=None, roots=(), keep=None) -> Problem`

`Problem(model: dynacert.model.Model, spec: Spec, outputs: {guarantee: model var}, text)`.
It is untrusted and simple. From the flat spec model it writes a problem model (`text`) that
removes every block, and gives each bound plant name its meaning:

| Block | In the problem model |
|---|---|
| Interval | the parameter, bound to `nominal` (uncertain parameter) |
| Box | the state's `start` = `nominal` (initial set) |
| PeakBounded, BallBounded, VaryingInterval | `input` (disturbance) |
| Reference | `input` per output (reference inputs; derivative chain in `Spec`) |
| Guarantee | the aliased plant variable, or `output Real '<g>.u'` with its equation |
| ReferenceEnvelope, Horizon | nothing (Spec only) |

The front end drops the binding equations and the blocks' own simulation equations. A
self-targeted output (`u.y`) is declared as an input or parameter of that name. rumoca's
`sympy-dae` target (`DYNACERT_RUMOCA`, else the DynaCert 1 physical/pinned binary;
`DYNACERT_TARGETS`) compiles the problem model, and `dynacert.model.load` reads it. The
quotes rumoca keeps on flat names are stripped, so model names equal Spec targets
(`plant.x`, `e.u`).

Caveat: the Python model's equation list is that of the problem model, not of the full spec
model. Lean emitters that index equations must map against the claim generator's own view.
