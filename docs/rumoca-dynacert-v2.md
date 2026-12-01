# rumoca for DynaCert 2.0 (D14): handoff

Owner: agent `rumoca`. rumoca worktree: `/home/micah/Research/development/rumoca/rumoca-dynacert-v2`
(branch `dynacert-v2`, from `dynacert-lean` 36cf1a10f). The changes are uncommitted, for the user's review.

## What it provides

| Need | Where | How to call it |
|---|---|---|
| Non-Real parameters (String, Integer, Boolean, enumeration) | `examples/codegen/lean_dae`, `examples/codegen/sympy_dae` (templates) | as before. lean-dae: `ℤ`/`Bool`/`String`/`ℕ` (enumeration ordinal, 1-based) fields of `Params`. sympy-dae: integer or plain symbols, plus a `scalar` key in each variable record |
| Class provenance | flat IR field `component_provenance` (Rust, `rumoca-phase-flatten/src/provenance.rs`) | CLI `rumoca compile Spec.mo --model Spec --source-root <DynaCert dir> --emit provenance-json -o prov.json`. Python `model.provenance()` (or `model.to_dict("provenance")`) |
| Deep model `Dynacert.Sem.ODE` with an agreement lemma | `examples/codegen/dynacert_sem` (template target `dynacert-sem`) | CLI `rumoca compile Plant.mo --model Plant --target <worktree>/examples/codegen/dynacert_sem --output out`. Python `model.codegen("<worktree>/examples/codegen/dynacert_sem")` |

## Picking it up from dynacert2

Do **not** use `/usr/bin/python3`'s installed `rumoca` (DynaCert 1's, 0.10.3): it cannot load these
target directories. The new build is separate:

```sh
W=/home/micah/Research/development/rumoca/rumoca-dynacert-v2
export DYNACERT_RUMOCA=$W/target/debug/rumoca          # CLI (frontend.rumoca_bin() reads it)
export DYNACERT_TARGETS=$W/examples/codegen            # target dirs (frontend.DEFAULT_TARGETS reads it)
export PYTHONPATH=$W/target/dynacert-py${PYTHONPATH:+:$PYTHONPATH}   # Python binding; shadows ~/.local's rumoca
/usr/bin/python3 -c 'import rumoca; print(rumoca.__file__)'   # -> .../target/dynacert-py/rumoca/__init__.py
```

The `claim` agent can read one variable, `DYNACERT_RUMOCA_V2=$W`, and derive the three paths above
from it. Python example:

```python
import rumoca
s = rumoca.Session(roots=[".../dynacert2/modelica/DynaCert", "Plant.mo"])
m = s.load("Spec.mo", model="Spec")
prov = m.provenance()      # list of dicts, one per class-typed component instance
plant = rumoca.Session().load("Plant.mo", model="Plant")
files = {f.path: f.content for f in plant.codegen(W + "/examples/codegen/dynacert_sem").files}
sem = files["Plant/Sem.lean"]; shallow = files["Plant.lean"]; prelude = files["Rumoca/Prelude.lean"]
```

Rebuild (capped, as the rules say):

```sh
cd $W && systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10 \
  env CARGO_BUILD_JOBS=4 cargo build -p rumoca --bin rumoca --offline
cd $W/crates/rumoca-bind-python && systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 \
  nice -n 10 env CARGO_BUILD_JOBS=4 maturin build --profile dev -i /usr/bin/python3 -o $W/target/dynacert-wheels
/usr/bin/python3 -m pip install --no-deps --upgrade --target $W/target/dynacert-py $W/target/dynacert-wheels/rumoca-*.whl
```

The templates are read from disk on every call, so a template change needs no rebuild.

## `dynacert-sem`: `<Model>/Sem.lean`

The target writes `Rumoca/Prelude.lean`, `<Model>.lean` (the shallow lean-dae model, same templates
by symlink), `Rumoca/Fn/…`, and `<Model>/Sem.lean`. `Sem.lean` imports `Dynacert.Sem.Model` and
`<Model>`, in namespace `<Model>.Sem`:

| Definition | Meaning |
|---|---|
| `stateNames`, `inputNames`, `paramNames : List String` | Modelica names in index order: `Expr.state i`, `Expr.input j`, `Expr.param l`, each in **declaration order** (Real scalars only) |
| `paramValues : Fin k → ℚ` | each parameter's binding evaluated **exactly** (Lean evaluates the ℚ term; decimal literals are exact). No binding: its start value (MLS §4.4.4) |
| `bind_<name> : Expr`, `paramBindings : List (ℕ × Expr)` | for a parameter whose binding mentions other parameters (`dxy = 0.12/m`): the binding over `Expr.param`. It still has its own index and value |
| `par_<name> : Expr`, `derivedParamNames` | only a parameter whose value is not rational (`sqrt(2)`) is substituted (no index) |
| `alg_<name> : Expr`, `algNames` | each algebraic variable after substitution, in dependency order; a later definition names an earlier one (`alg_T` uses `alg_b3x`). Guarantees can use them |
| `model : ODE n m k` | `f := ![…]`, from the equations `der(x) = e` |
| `start : Fin n → Expr`, `fixed : Fin n → Bool` | start values (over the parameters; `0` when absent) and their `fixed` flags |
| `toParams p`, `toInputs w`, `toStates x`, `toAlgebraics p x w`, `toDerivatives p x w` | deep vectors → the shallow lean-dae structures (`get p l` per field) |
| `theorem agrees (t p x w)` | `<Model>.Equations t (toParams p) (toInputs w) (toStates x) (toStates (model.rhs p x w)) (toAlgebraics p x w)` |
| `theorem paramValues_bound` | `<Model>.Params.Bound (toParams fun l => (paramValues l : ℝ))` |
| `theorem start_initial (p)` | `<Model>.Initial (toParams p) (toStates fun i => (start i).eval p 0 0)` |

The proofs use one fixed script: `simp only [<defs>, Expr.eval, cast lemmas, ↓reduceIte]`, then for
each conjunct `with_reducible rfl`, `push_cast; ring` or `norm_num`. They are checked with
`scripts/lean-capped.sh -m 8G lake env lean` (no `sorry`, no `native_decide`) on: **Rdd2Hover**
(12 states, 6 inputs, 18 params, 11 algebraics; about 30 s for both files), **ClosedLoop**
(dynacert2/examples/ClosedLoop), rumoca's ClosedLoop, the repro `BooleanParameterRejected`, and
models with non-Real parameters, derived parameters and an unused algebraic variable that cannot be expressed.

### Conventions, compared with `python/dynacert/claim/build.py`

- Index order is declaration order for states, inputs and parameters, as in build.py.
- **Parameters:** every Real scalar parameter gets an index, including one fixed by the plant, with
  its exact value in `paramValues`. Use `(v, v)` with `v = paramValues l` as its range. Nothing is
  folded into a constant. Two differences from build.py:
  1. build.py numbers only the parameters that `f` and the guarantees use. `dynacert-sem` numbers
     all Real parameters (it compiles the plant alone and does not know the guarantees). To match,
     re-index, or keep the unused ones with `(v, v)` ranges.
  2. A parameter whose binding mentions another (`dxy = 0.12/m`) keeps its index here, with value
     3/50, and `bind_dxy` gives `.div (.const 0.12) (.param 1)`. build.py substitutes the binding
     only when it depends on an Interval-bound parameter. To get the same result, substitute
     `bind_<name>` for `.param l` when the spec ranges a parameter it depends on.
- **Non-Real parameters** get no index. They are fixed at their bindings: an `if` on them is decided
  statically, and an Integer or enumeration parameter in a Real expression is `.const`.
- **Inputs** are the plant's `input` variables. To make a spec block's output an input, compile a
  plant or problem model in which it is an `input Real` (as `frontend.py`'s problem model does).

### Fails closed (`unsupported-feature:dynacert-sem-*`)

- `implicit-equation`: any equation other than `der(x) = e`, `e = der(x)`, `y = e` or `e = y`.
  This includes `m*der(v) = F` and a second equation for the same algebraic variable.
- `expression` / `algebraic-loop`: a state derivative needs a definition outside the grammar
  (`if` on states/inputs/Real parameters, `abs`, `min`/`max`, function calls, `time`, a
  non-integer power other than `^0.5`), or an algebraic loop. If an algebraic variable is not needed
  and cannot be expressed, it is omitted with a comment, and then no `agrees` is emitted.
- `array`: array variables or equations (scalar models only, for now).
- Events, initial equations, clocks: as lean-dae.

## Class provenance (`--emit provenance-json`, `model.provenance()`)

One record per class-typed component instance. Elements of an array of components get one
record each, e.g. `w[1]` and `w[2]`.

```json
{"path": "e2", "class_name": "MyBound", "declared_class": "MyBound",
 "class_file": "/…/Spec.mo", "top_package": "MyBound", "extends": ["DynaCert.Guarantee.Bound"],
 "redeclared": false, "redeclare_modifiers": false, "class_overrides": false, "modified_class": true,
 "modifiers": [{"name": "limit", "text": "limit = 0.3", "each": false, "is_final": false, "redeclare": false}, …],
 "parameters": [{"name": "limit", "flat_name": "e2.limit", "binding_text": "0.3",
                 "value": {"kind": "rational", "value": "3/10"}}, …]}
```

- `class_name`: the class actually instantiated, fully qualified, after redeclarations.
  `declared_class`: the class the declaration names. `redeclared`: they differ.
- `extends`: the instantiated class's bases, transitively. `modified_class` is true when
  `redeclared`, `redeclare_modifiers`, `class_overrides`, or `extends` is non-empty. Decision R4
  accepts a record exactly when `class_name` starts with `DynaCert.Assume.` or `DynaCert.Guarantee.`
  (or is `DynaCert.Horizon`) and `modified_class` is false.
- `modifiers`: the modifiers written on the declaration, with their source text. `parameters`:
  the effective parameters that are direct members of the instance, after all modifications.
  `value` is exact: `rational` ("p/q"; decimal literals are read from their shortest round-trip
  text), `integer`, `boolean`, `string`, `enumeration` (`value` qualified name plus `ordinal`), or
  `array`. A Real parameter bound to an Integer literal is `rational`. `value` is absent when the
  binding is not a constant (e.g. a function call).

## Known gaps

- dynacert-sem is scalar only.
- The agreement script is untested on `x^0.5` (deep `.sqrt`, shallow `rpow`) and on `tan`. These
  render, but `agrees` may need `Real.sqrt_eq_rpow` / `Real.tan_eq_sin_div_cos` added.
- This branch does not have the `dynacert-physical-structure` commit (a3a96a7bf: `physical`, `path`,
  `EQUATION_ORIGINS` in sympy-dae), which v2's `frontend.py` may read with `r.get`. It is orthogonal
  and can be merged.
- `binding_text` and the modifier `text` come from rumoca's spans. Some spans stop before a closing
  `}` or start after `(` or `if`; the exporter widens them to balanced brackets.

## rumoca issues found (for upstream)

1. **A `model` that extends a `block` is rejected as a redeclaration.** `redeclare MyX g` with
   `model MyX extends L.H; end MyX;` and `replaceable L.H g`, where `L.H` is a `block`, fails with
   `redeclaration of g violates constrainedby: MyX is not a subtype of L.H`. OpenModelica 1.26.1
   `checkModel` accepts it, and with `block MyX` rumoca does too. rumoca 0.10.3 shows the same.
   Repro (one file, `T.mo`):
   ```modelica
   package L block H parameter Real T = 1; end H; end L;
   model MyX extends L.H; end MyX;
   model Holder replaceable L.H g; end Holder;
   model T Holder h(redeclare MyX g); Real x(start = 0, fixed = true); equation der(x) = -x; end T;
   ```
2. **Expression spans are off by a token at the edges.** Seen in flat bindings and AST modifiers:
   `bound = {0.1, 0.2}` spans to `0.2` without the `}`; `(min + max) / 2` starts at `min`; an
   `if`-expression binding starts at its first condition. The provenance exporter works around
   this. Diagnostics underline the same ranges.
3. Already in `docs/transcription.md`, now fixed in the templates on this branch:
   `BooleanParameterRejected` (and the Integer, String and enumeration cases).
4. **flat-modelica rejected compact `for` families** (fixed on this branch, 2026-11-18).
   `render("flat-modelica")` / `--emit flat-mo` of a model with a state-derivative `for` equation
   (DynaCert's `Reference` integrator chain, e.g. ClosedLoopTracking) failed with `EC007 scalar
   equation view is unavailable for structured family`. The cause predates DynaCert: the 0.10.1
   line that `dynacert-lean` is based on (merge base fa0610dc8) keeps such families compact and
   refuses to print them. Upstream fixed it in 33c211417 (0.10.3, `flat_family_loops`: print the
   family as its source `for` loop). This branch now carries that piece, ported:
   `crates/rumoca-phase-codegen/src/codegen/flat_family_loops.rs`, its wiring in `codegen/mod.rs`,
   and the flat-modelica template. Unlike 0.10.3, it does not quote flat names
   (`'plant.x'`). The wheel in `target/dynacert-py` is rebuilt.
