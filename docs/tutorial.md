# Tutorial: certify a mass-spring-damper

This tutorial takes a plain Modelica model to a theorem the Lean kernel has checked:

> For every disturbance force with |d(t)| ≤ 1 N, the mass, starting at rest, never moves more than 1 m.

It takes about five minutes of machine time. Along the way you will see:

- every file DynaCert writes, including rumoca's intermediate files;
- the Monte Carlo runs;
- the worst-case disturbance an optimizer found.

The two input files are in `examples/tutorial/`.

## 0. Setup

You need three things:

- **This repository**, on branch `v2`.
- **The Lean library, built once.** Run `cd lean && ../scripts/lean-capped.sh lake build` (about 3 minutes, peak 6.5 GB). See `docs/lean.md`.
- **A rumoca build from branch `dynacert-upstream`** (its CLI and Python binding). DynaCert finds it automatically when it sits next to this repository at `../rumoca/rumoca-dynacert-up`. Otherwise set `DYNACERT_RUMOCA_V2` to its folder (see `docs/rumoca-dynacert-v2.md`). The code-generation targets are in this repository (`rumoca-targets/`).

The commands below run DynaCert 2 from the checkout:

```bash
alias dynacert='PYTHONPATH=python /usr/bin/python3 -m dynacert'
```

## 1. The plant: plain Modelica

`examples/tutorial/MassSpringDamper.mo` is an ordinary model. It is a mass on a spring and damper, held at rest by a PD controller, and pushed by an outside force `d`. Nothing in it mentions DynaCert.

```modelica
model MassSpringDamper
  parameter Real m = 1.0 "Mass [kg]";
  parameter Real c = 0.2 "Damping coefficient [N*s/m]";
  parameter Real k = 1.0 "Spring constant [N/m]";
  parameter Real kp = 2.0 "Proportional gain [N/m]";
  parameter Real kd = 0.8 "Derivative gain [N*s/m]";

  input Real d "Disturbance force [N]";

  Real x(start = 0, fixed = true) "Position [m]";
  Real v(start = 0, fixed = true) "Velocity [m/s]";
  Real F "Control force [N]";
equation
  F = -kp*x - kd*v;
  der(x) = v;
  der(v) = (F + d - c*v - k*x) / m;
end MassSpringDamper;
```

## 2. The spec: what you assume and what you require

`examples/tutorial/MassSpringDamperSpec.mo` is a second, separate model. It uses the plant and attaches blocks from the `DynaCert` library:

```modelica
model MassSpringDamperSpec "Position stays within 1 m under any disturbance up to 1 N"
  DynaCert.Assume.PeakBounded d(bound = 1.0) "Disturbance force, |d(t)| <= 1 N";
  MassSpringDamper plant;
  DynaCert.Guarantee.Bound x(limit = 1.0, id = "MSD-1") "Position [m]";
equation
  plant.d = d.y;     // the disturbance drives the plant's input
  x.u = plant.x;     // the guarantee is about the plant's position
end MassSpringDamperSpec;
```

- **`Assume.PeakBounded`** means: the signal stays within ±`bound` at all times. Apart from that bound, the signal is arbitrary: any shape, any switching.
- **`Guarantee.Bound`** means: |`u`| ≤ `limit` at all times. The `id` is your requirement number.
- **The plant's `fixed = true` start values** (x = 0, v = 0) are part of the claim.

The full list of blocks and their meanings is in `docs/spec-library.md`.

## 3. Prove it

```bash
dynacert prove examples/tutorial/MassSpringDamper.mo examples/tutorial/MassSpringDamperSpec.mo -o out/msd
```

Real output:

```text
rumoca: rumoca 0.10.1 (dynacert-v2@36cf1a10f4+dirty, …/rumoca/rumoca-dynacert-v2)
MassSpringDamperSpec: claim about MassSpringDamper (2 states, 1 inputs, 5 parameters, 1 guarantees) -> out/msd/Spec.lean
5 method(s), policy all
lmi: Lean build of Cert.lean (capped at 8G)
lmi: Lean build ok in 32 s
lmi: built certified
polyhedral: candidate found, not built (emit not available: emit: method polyhedral has no emitter yet)
switched: refused: no if-expressions in the equations (not a switched model)
sector: refused: the closed loop is linear: no residual channels (use lmi)
compose: refused: the closed loop is linear: no residual channels (use lmi)
lake build of out/msd (capped at 8G)
MSD-1: proved  margin [+0.156, n/a]  (kept 0.8439 from lmi)
out: out/msd  (report.pdf, record.json, Cert.lean)
```

The whole run takes about 1.5 minutes. The first line names the rumoca build used.

`prove` does four things:

1. **Writes the claim.** rumoca compiles the plant and spec, and DynaCert turns them into `Spec.lean`, the exact statement to be proved. The claim depends on those two files only, never on how it gets proved.
2. **Searches.** It runs every certificate method, cheapest first. Each method either refuses with a reason or finds a bound:
   - lmi proves |x| ≤ 0.8439;
   - polyhedral would give a slightly tighter 0.8371, but it has no Lean emitter yet.
3. **Writes and checks the proof.** It writes `Cert.lean` and has Lean check it, under a memory cap.
4. **Reports the verdict.** "Proved" is reported only when Lean accepts the proof *and* `#print axioms certified` lists only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). A `sorry` anywhere would show up there and block the verdict.

The **margin** is (limit − bound) / tolerance = (1 − 0.8439) / 1 = +0.156. A positive margin means the guarantee is met with room to spare.

## 4. What was proved: read `Spec.lean`

`out/msd/Spec.lean` is the only file you need to trust. Its docstring states the claim in words:

```text
**Model** (2 states x, 1 inputs w, 5 parameters p; algebraic variables substituted):
* x0 = plant.x  (Position [m])          * w0 = plant.d  (Disturbance force [N])
* x1 = plant.v  (Velocity [m/s])        * p0 = plant.m = 1, p1 = plant.c = 0.2, ...
* d/dt plant.x = plant.v(t)
* d/dt plant.v = (-(plant.kp·plant.x(t)) - plant.kd·plant.v(t) + plant.d(t) - plant.c·plant.v(t) - plant.k·plant.x(t))/plant.m

**Claim.** For every horizon T ≥ 0, every parameter value in the ranges above, every input w
measurable on [0, T] with
* |plant.d(t)| ≤ 1 for almost every t  (`d`)
and every solution x on [0, T] starting at plant.x(0) = 0, plant.v(0) = 0,
the following hold for every t ∈ [0, T]:
* **MSD-1** (`x`): |plant.x(t)| ≤ 1
```

The definitions below the docstring are what Lean actually checks. Each variable gets a short name, and the model is written with the `sem%` notation, so it reads like the Modelica:

```lean
namespace MassSpringDamperSpec.Vars

/-! States (`Expr.state i`). -/
abbrev x : Dynacert.Sem.Expr := .state 0  -- plant.x  Position [m]
abbrev v : Dynacert.Sem.Expr := .state 1  -- plant.v  Velocity [m/s]

/-! Inputs (`Expr.input i`). -/
abbrev d : Dynacert.Sem.Expr := .input 0  -- plant.d  Disturbance force [N]

/-! Parameters (`Expr.param i`). -/
abbrev m : Dynacert.Sem.Expr := .param 0  -- plant.m  Mass [kg]
abbrev c : Dynacert.Sem.Expr := .param 1  -- plant.c  Damping coefficient [N*s/m]
abbrev k : Dynacert.Sem.Expr := .param 2  -- plant.k  Spring constant [N/m]
abbrev kp : Dynacert.Sem.Expr := .param 3  -- plant.kp  Proportional gain [N/m]
abbrev kd : Dynacert.Sem.Expr := .param 4  -- plant.kd  Derivative gain [N*s/m]

/-! Algebraic variables, substituted, in dependency order (rumoca's
`MassSpringDamper.Sem.alg_*`). -/
abbrev F : Dynacert.Sem.Expr := sem% -(kp * x) - kd * v  -- plant.F  Control force [N]

end MassSpringDamperSpec.Vars


open MassSpringDamperSpec.Vars in
def problem : Dynacert.Sem.Problem 2 1 5 1 where
  model := ⟨![sem% v,
      sem% (F + d - c * v - k * x) / m]⟩
  params := ![
    ((1 : ℚ), (1 : ℚ)),  -- m = 1
    ((1/5 : ℚ), (1/5 : ℚ)),  -- c = 0.2
    ((1 : ℚ), (1 : ℚ)),  -- k = 1
    ((2 : ℚ), (2 : ℚ)),  -- kp = 2
    ((4/5 : ℚ), (4/5 : ℚ))]  -- kd = 0.8
  init := ![
    some ((0 : ℚ), (0 : ℚ)),  -- x(0) = 0
    some ((0 : ℚ), (0 : ℚ))]  -- v(0) = 0
  peak := [
    (0, (1 : ℚ))]  -- |d| ≤ 1 a.e.
  guar := ![
    { e := sem% x, kind := .bound, limit := (1 : ℚ) }]  -- MSD-1 (x)

/-- The model of `problem` is rumoca's `MassSpringDamper.Sem.model` (linked to the plant's lean-dae equations by `agrees`). -/
theorem problem_model : problem.model = MassSpringDamper.Sem.model := rfl
```

`sem%` (`lean/Dynacert/Sem/Notation.lean`) turns ordinary arithmetic into DynaCert's expression trees as the file is read. Lean ends up with the same object it would get from writing the trees out by hand, so the notation only changes how the claim looks, not what it says. Set `DYNACERT_READABLE_SPEC=0` to see the raw tree form.

The last line ties the claim to rumoca's own export of the plant (`Model/Sem.lean`, step 8). The model in the claim is, symbol for symbol, the one rumoca compiled.

A few terms in that statement:

- **Measurable / almost every t.** The disturbance may be as rough as you like: it can switch instantly, infinitely often. It only has to stay within its bound apart from isolated instants.
- **Every solution on [0, T].** "Solution" here means the integral form x(t) = x(0) + ∫₀ᵗ f. That is the standard meaning when the input is rough.
- **Every horizon T.** The bound holds forever, not just over a simulated window.

The exact meaning of each block, and why the claim is phrased this way, is in `docs/semantics.md`. The Lean definitions are in `lean/Dynacert/Sem/Spec.lean`.

## 5. The proof: `Cert.lean`

`out/msd/Cert.lean` (132 lines) was generated by the lmi method. Its job is to prove `problem.Claim`, and it contains only three kinds of thing:

- **Data.** A matrix `P` defines an energy-like function V(x) = xᵀPx. There is also a decay rate `α` and a disturbance weight `γ`:

  ```lean
  def D0 : QCData 2 1 1 0 0 where
    A := ![!![0, 1; -3, -1]]
    B := !![0; 1]
    P := !![2271542/766369, 25445/103323; 25445/103323, 240402/233201]
    α := (209308/438085 : ℚ)
    ...
  ```

- **Exact checks.** Every matrix inequality comes with a rational factorization. Lean checks each one by computing exactly (`decide +kernel`), with no floating point.
- **Wiring into one library theorem.** `lmi_sound` was proved once in the library and is reused for every model. No model gets its own hand-written proof:

  ```lean
  theorem main : problem.Claim :=
    problem.claim_of_claimWith (by decide +kernel)
      (lmi_sound rfl (by decide +kernel) (by decide +kernel) link)

  theorem certified : problem.Claim := Cert.main
  ```

The idea behind `lmi_sound`: V can't grow past a level `c` while |d| ≤ 1. Every x with V(x) ≤ c also has |x| ≤ 0.8439. So the position never leaves that bound.

The Python code that found `P` is **not** trusted. If it got anything wrong, Lean would reject the file.

## 6. Re-check the proof with Lean alone

`out/msd` is a self-contained Lean project. Anyone can re-check it without the Python package:

```bash
cd out/msd
rm -rf .lake && lake build            # Build completed successfully
lake env lean --stdin <<< $'import Cert\n#print axioms certified'
# 'certified' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`scripts/audit_cert.py --strict Spec.lean Cert.lean` also checks the certificate. It confirms that `Cert.lean` uses only data definitions and an allowed list of tactics, and that nothing adds new assumptions.

## 7. Simulate: Monte Carlo and the worst case

A proof says the bound holds. Simulation shows how close real disturbances get to it.

```bash
dynacert validate examples/tutorial/MassSpringDamper.mo examples/tutorial/MassSpringDamperSpec.mo -o out/msd -n 100
# MSD-1: proved  margin [+0.156, +0.25]  (kept 0.8439 from lmi, worst run 0.7497)
dynacert plot out/msd                    # writes out/msd/plots/runs.png and worst.png
```

Both commands also refresh `out/msd/report.pdf`.

`validate` runs two kinds of simulation:

- **Random disturbances (Monte Carlo).** It simulates random signals within ±1 N.
- **An optimized worst case (falsification).** It searches for the disturbance that pushes x as far as possible.

The worst case found reaches |x| = 0.7497. So the true worst case lies between 0.7497 (reached) and 0.8439 (proved). That is the margin interval [+0.156, +0.25].

![Monte Carlo runs](img/tutorial-runs.png)

*Grey: 50 random-disturbance runs. Orange: the worst case found by optimization. Red dashed: the 1 m limit. Blue: the proved bound, 0.8439 m. No run can cross the blue line, because the theorem forbids it.*

![Worst-case disturbance](img/tutorial-worst.png)

*Left: the disturbance the optimizer found. It switches between ±1 N in step with the oscillation and pumps energy in, like pushing a swing. Right: the position it produces.*

The optimizer only finds candidates; the theorem covers every disturbance. In the right-hand plot, x is still growing at t = 10 s, the end of the simulation. A longer simulation would push the worst run closer to the proved bound, but it could never cross it.

`out/msd/report.pdf` (two pages) contains the claim in plain language, the verdict table, both figures and the proof's provenance.

## 8. Behind the scenes: rumoca's files

DynaCert uses the rumoca Modelica compiler to read the models. Every intermediate file is kept in `out/msd/backend/rumoca/`, and its `README.txt` lists what each file is. None of these files is trusted; the claim is `Spec.lean`.

**`flat/MassSpringDamperSpec.flat.mo`** is the spec flattened: the plant and the blocks inlined into one model with dotted names. The claim generator reads this file.

```modelica
  ...
  Real plant.F(start = 0.0) "Control force [N]";
  ...
equation
  plant.F = ((-(plant.kp * plant.x)) - (plant.kd * plant.v));
  der(plant.x) = plant.v;
  der(plant.v) = ((((plant.F + plant.d) - (plant.c * plant.v)) - (plant.k * plant.x)) / plant.m);
```

**`provenance.json`** records which DynaCert blocks were found. rumoca reports, for every component, the class it was actually instantiated from, the file that class came from, and whether it was extended or redeclared. DynaCert accepts exactly the library's `DynaCert.Assume.*` and `DynaCert.Guarantee.*` classes. You may set a block's parameters, but extending or redeclaring a block is rejected. No annotations are involved.

```json
"recognizer": "rumoca provenance",
"blocks": [
  {"instance": "d", "class": "DynaCert.Assume.PeakBounded", "kind": "Assume.PeakBounded", "interface": "d.y"},
  {"instance": "x", "class": "DynaCert.Guarantee.Bound",    "kind": "Guarantee.Bound",    "interface": "x.u"}
]
```

**`sem/MassSpringDamper.lean`** is rumoca's readable Lean export of the plant, copied to `out/msd/Model.lean`:

```lean
def Equations (t : ℝ) (p : Params) (u : Inputs) (x dx : States) (y : Algebraics) : Prop :=
  y.F = -(p.kp * x.x) - p.kd * x.v
  ∧ dx.x = x.v
  ∧ dx.v = (y.F + u.d - p.c * x.v - p.k * x.x) / p.m
```

**`sem/MassSpringDamper/Sem.lean`** is the same plant as expression trees, the form the claim uses, copied to `out/msd/Model/Sem.lean`. It ends in a lemma, `agrees`, that Lean checks: the trees mean exactly the readable equations above.

```lean
def model : ODE 2 1 5 where
  f := ![(.state 1), (.div (.sub (.sub (.add alg_F (.input 0)) (.mul (.param 1) (.state 1))) (.mul (.param 2) (.state 0))) (.param 0))]

theorem agrees (t : ℝ) (p : Fin 5 → ℝ) (x : Fin 2 → ℝ) (w : Fin 1 → ℝ) :
    MassSpringDamper.Equations t (toParams p) (toInputs w) (toStates x) (toStates (model.rhs p x w))
      (toAlgebraics p x w) := by ...
```

So the chain is: your Modelica → rumoca's readable equations → (`agrees`) rumoca's trees → (`problem_model`) the claim in `Spec.lean`.

**`sympy/MassSpringDamperSpec_problem.mo` and `sympy/py/MassSpringDamperSpec_problem.py`** are the problem model and its Python/sympy export. In the problem model, each block is replaced by what it means. The search methods and simulators use the Python export:

```python
def equations(call=_call):
    return [
        Eq(Y["plant.F"], ((-(P["plant.kp"] * X["plant.x"])) - (P["plant.kd"] * X["plant.v"])), evaluate=False),
        Eq(DX["plant.x"], X["plant.v"], evaluate=False),
        Eq(DX["plant.v"], ((((Y["plant.F"] + U["plant.d"]) - (P["plant.c"] * X["plant.v"])) - (P["plant.k"] * X["plant.x"])) / P["plant.m"]), evaluate=False),
    ]
```

You can also produce these exports with rumoca directly, without DynaCert. `W` is the `rumoca-dynacert-v2` folder:

```bash
cd examples/tutorial
$W/target/debug/rumoca compile MassSpringDamper.mo --model MassSpringDamper --target $W/examples/codegen/lean_dae     --output exports/lean
$W/target/debug/rumoca compile MassSpringDamper.mo --model MassSpringDamper --target $W/examples/codegen/dynacert_sem --output exports/sem
$W/target/debug/rumoca compile MassSpringDamper.mo --model MassSpringDamper --target $W/examples/codegen/sympy_dae    --output exports/python
```

Edit the plant, for example `kp`, and rerun them to watch the change appear in each export.

The other files from the run are in `out/msd/backend/`:

- `certs/`: the method's data and the axiom log;
- `runs/`: Monte Carlo runs as CSV;
- `falsify/`: the worst case found, including the disturbance signal;
- `lake-build.log`: the Lean build output.

## 9. Things to try

**Break it.** Lower the limit to `limit = 0.7` in the spec and run `prove` again:

- lmi's bound of 0.8439 no longer fits, so the guarantee can't be proved;
- `validate` then finds a run above 0.7, so the verdict becomes **violated**, with a counterexample in `backend/falsify/`.

**Find the largest disturbance it can take.** `maximize` scales the named blocks' bounds up and down, screening each level by the search alone and skipping Lean. It then proves the best level it found:

```bash
dynacert maximize examples/tutorial/MassSpringDamper.mo examples/tutorial/MassSpringDamperSpec.mo --scale d -o out/msd-max
```

```text
pass at 1  (lmi meets every limit)
fail at 2  (lmi: MSD-1 1.688 > 1)
fail at 1.5  (lmi: MSD-1 1.266 > 1)
fail at 1.25  (lmi: MSD-1 1.055 > 1)
pass at 1.125  (lmi meets every limit)
fail at 1.1875  (lmi: MSD-1 1.002 > 1)
pass at 1.15625  (lmi meets every limit)
pass at 1.17188  (lmi meets every limit)
scale: 1.17188 on d (MassSpringDamperSpecScaled.mo)
  lmi: built [MSD-1 0.9888]
MSD-1: proved  margin [+0.0112, n/a]  (kept 0.9888 from lmi)
```

So the controller provably keeps |x| ≤ 1 m for any disturbance up to about 1.17 N. The scaled spec it proved is saved as `out/msd-max/MassSpringDamperSpecScaled.mo`.

**Tune the controller.** Change `kp` or `kd` in the plant and run `prove` again. The claim changes with the plant, and so does the bound. A stiffer `kp` should give a smaller bound; compare the two `prove` outputs.

## Current limitations

- **rumoca's `dynacert-v2` build is required.** It is a development branch, not yet released. Its expression-tree export handles scalar models only; plants with array variables are refused with a clear message.
- **Only lmi has a Lean emitter so far.** The sector and compose emitters for nonlinear models are in progress.
