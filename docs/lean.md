# The Lean library and the certificate audit

`lean/` is the Lean project: the proved-once DynaCert library (`lean/Dynacert/`), rumoca's shared
modules (`lean/Rumoca/`), and the `Certs` library for generated certificates
(`certs/Certs/<Model>/*.lean`, built from `lean/` with `srcDir = "../certs"`). Pins (Lean
v4.29.1, Mathlib `5e932f97`, gnc_lean `0c01537b`) are in `lean/lakefile.toml` and
`lean/lake-manifest.json`; see [reproducibility.md](reproducibility.md).

Build (always through the cap; never a bare `lake build`):

```sh
cd lean
LEAN_NUM_THREADS=3 ../scripts/lean-capped.sh lake build Dynacert Rumoca
LEAN_NUM_THREADS=3 ../scripts/lean-capped.sh lake build Certs.ClosedLoopTracking.Cert   # one model
```

`LEAN_NUM_THREADS` bounds how many Lean processes lake runs at once. Lake's default (one per
core, 22 here) exceeds the 8 GB cap and is OOM-killed; 3 fits (peak resident 6.5 GB).

## Contents

Carried over from DynaCert 1 (`../dynacert/Dynacert`, same module names `Dynacert.*`):

| Area | Modules | What it provides |
|---|---|---|
| Core | `QuadForm`, `System`, `Dissipation`, `Tube` | Quadratic forms, `PSDWitness` (exact rational `M = Lᵀ diag(d) L`, checked by `decide +kernel`), systems, dissipation certificates, regional quadratic tubes with right derivatives |
| Linear | `LTI`, `Channels`, `Polytopic`, `Supply`, `Funnel`, `Polyhedral`, `Scalar`, `Symmetry` | LTI and polytopic certificates, multi-channel peak supply, funnels and initial boxes, polyhedral invariant sets, rumoca array scalarization, symmetry reduction of vertex LMIs |
| Sector | `LMI`, `Invariance`, `Cert`, `Atoms` | Sector-multiplier certificates and invariant ellipsoids; sector/peak bounds of the nonlinear atoms (`sin`, `cos`, `√(s²+h²)`, `√(1−Σx²)`, `atan2`) |
| Normal | `QC` | The normal form `QCCert`: polytope of linear maps plus quadratic constraints |
| Lie | `LogErrorWithin`, `LogTube`, `NormalTube`, `Field`, `Supply`, `Link`, `PhysicalOutput`, `SO3`, `QuatFn`, `Kepler`, `PDControl`, `PDTube` | SE₂(3) log-error dynamics and tubes (`log_tube`, normal-form tube), links from rumoca's array states, quaternion functions as rumoca transcribes them |
| Prob | `Scenario` | Scenario bounds for Monte Carlo validation |
| Compose | `AssumeGuarantee` | Layered assume–guarantee by first exit (imported by `Lie`) |
| Nonlinear | `Enclosure`, `TrigBounds`, `UnivariateSOS`, `SOSFunnel`, `FunnelLink` | Mean-value enclosures, rational `cos`/`sin` bounds (imported by `Sector`), univariate matrix SOS and certified funnels (used by DynaCert 1's funnel certificates) |
| Rumoca | `Rumoca.Prelude`, `Rumoca.Fn.LieGroups.*` | rumoca's prelude and one module per Modelica function; generated `Model.lean` files import them; must stay byte-identical to rumoca's output (`scripts/ci.sh` checks the prelude) |

Left out: `Dynacert/Examples/` (the hand-written MassSpringDamper example) and every per-model
certificate (they are generated into `certs/`). `Compose` and `Nonlinear` were carried whole
because `Lie` and `Sector` import them and DynaCert 1 certificates use the rest. `Lie.PDControl`
and `Lie.PDTube` are controller-specific; the spec migrates them onto `log_tube_qc` later, and
they stay until then because nothing else proves the PD spacecraft tube.

`lean/AxiomCheck.lean` collects the axioms behind every declaration of the `Dynacert` and
`Rumoca` modules (880 declarations at carry-over) and fails unless they are within the policy.

## Trust policy

The trusted base is the Lean kernel, Mathlib, gnc_lean, this library, rumoca's
Modelica-to-Lean transcription, and a person reading `Spec.lean`.

- No `sorry`, `admit` or `native_decide` anywhere in `lean/` or in generated files.
- Axioms limited to `propext`, `Classical.choice`, `Quot.sound`. Checked for the whole library
  by `AxiomCheck.lean` (result at carry-over: exactly these three) and for each certificate's
  final theorem by the pipeline's `#print axioms`.
- Every matrix inequality is a `PSDWitness` checked by `decide +kernel` (kernel reduction, no
  compiler).
- Generated files contain data and wiring only, enforced by `scripts/audit_cert.py` (below).

## The certificate audit (`scripts/audit_cert.py`)

Pure token analysis: comments and strings are stripped, the file is tokenized, every tactic step
is located (after `by`, at the block's column, after `;`, `<;>`, `·`, `try`, `first |`, inside
`( … )` and `<;> [ … ]`), and each piece is checked against the tables at the top of the script.
No Lean build is needed. `Model.lean` (rumoca) and `Spec.lean` get the forbidden-token and
command checks only; every other file in a certificate directory (`Cert.lean`, `*Cert.lean`,
`*Link.lean`, `SectorM*`, `ComposeM*`, `FunnelSeg*`, …) gets all checks.

```sh
scripts/audit_cert.py certs/                 # pass/fail, legacy tactics as warnings
scripts/audit_cert.py --strict certs/        # legacy tactics are errors (DynaCert 2 target)
scripts/audit_cert.py --json certs/X/Cert.lean
```

Exit status 0 pass, 1 errors, 2 usage. Result on DynaCert 1's `certs/Certs` (72 models, 317
files): **0 errors**, 2717 legacy-tactic warnings. `--strict` fails them, by design.

### Forbidden everywhere (error)

| Construct | Why |
|---|---|
| `sorry`, `admit`, `sorryAx` | unproved goal |
| `native_decide`, `decide +native`, `Lean.ofReduceBool`, `ofReduceNat`, `trustCompiler` | trusts compiled code instead of the kernel (adds the `ofReduceBool` axiom) |
| `axiom` | a new axiom is an unchecked assumption |
| `implemented_by`, `extern`, `csimp`, `unsafe`, `partial`, `opaque` | code the kernel doesn't see or can't unfold |
| `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `notation`, `infix…`, `prefix`, `postfix`, `declare_syntax_cat` | new syntax can make a tactic name mean something else, which defeats a token audit |
| `run_cmd`, `run_tac`, `run_elab`, `#eval`, `initialize` | arbitrary meta code at elaboration time (can add declarations without the kernel's normal path) |
| `#exit` | the rest of the file would go unchecked |
| `set_option debug.skipKernelTC` (and any option not allowed below) | skips the kernel |
| `Lean.Meta`, `Lean.Elab.Tactic` | meta code |

### Allowed commands and options

Commands: `import` (roots `Certs.`, `Dynacert.`, `Rumoca.`, `Mathlib`, `GNC.` only), `set_option`,
`namespace`/`section`/`end`/`open`/`variable`, `def`/`abbrev`/`theorem`/`lemma`/`instance`/
`example`, modifiers `noncomputable`/`private`/`protected`, `@[…]` with attributes `simp`,
`reducible`, `irreducible`, `inline`, `local`, `instance`, and `#print`/`#check`. `Model.lean`/
`Spec.lean` additionally allow `structure`, `inductive`, `deriving`, `attribute`.

Options: `linter.*` (style only), `maxRecDepth`, `maxHeartbeats` (DynaCert 1 uses `0` and
`4000000`), `synthInstance.maxHeartbeats`/`maxSize`, `pp.*`. These bound resources or printing;
none changes what the kernel accepts, and `maxRecDepth` is needed by `decide +kernel` on large
rational witnesses.

### Shape checks

- Each `*Cert.lean` has exactly one `theorem certified : Spec.…` whose statement is a `Spec`
  proposition directly (DynaCert 1: `Spec.Claim bounds`), so the generator cannot prove a
  weaker statement under the expected name.
- No certificate file defines a `Spec.*` name or opens `namespace …Spec`, so it cannot shadow
  `Spec.Claim` with its own definition.
- DynaCert 2 (added for the emitters, D16, approved by the lead 2026-11-18): the generated
  Spec.lean has a top-level `def problem`, so `theorem certified : problem.Claim` is also
  accepted; `import Spec` is an allowed import, and the names declared in the sibling
  `Spec.lean` count as file-declared names (so `simp only [problem, …]` passes). The simproc
  `Nat.reduceLT` and `Fin.reduceSucc` are registered simp lemmas: they decide literal `Nat`
  comparisons and normalize `Fin.succ` of a literal; this is
  how `Sem.get v i` is read at a literal in-range index. A large certificate is split into
  modules (`CertCommon`, `CertM0`, …, imported by Cert.lean): imports `Cert*` without a dot
  are allowed, and names declared in such sibling files count as file-declared names.

Data definitions are not otherwise restricted: a `def` whose body is a term (rational matrices,
structures built from `by decide +kernel` fields) is checked like any other term.

### Tactics

**Core** (pass). The spec's list plus wiring that only applies given terms, names hypotheses,
or performs a split or normalization whose outcome the generator fixed:

| Tactic(s) | Rationale |
|---|---|
| `simp only [registered]`, `linear_combination`, `ring`, `norm_num`, `decide +kernel` | the spec's list (`decide` must carry `+kernel`) |
| `exact`, `exacts`, `refine`, `refine'`, `apply`, `show`, `change`, `rfl`, `trivial`, `constructor`, `use` | apply a term the file writes out; `show`/`change` only restate the goal up to defeq |
| `intro(s)`, `obtain`, `rcases`, `have`, `set`, `let`, `specialize` | name and destructure hypotheses |
| `rw`, `rwa`, `rewrite`, `erw`, `simp_rw`, `dsimp`, `unfold`, `delta`, `subst` | rewrite with named equations or unfold named definitions |
| `exact_mod_cast`, `push_cast`, `norm_cast`, `ring_nf`, `beta_reduce`, `funext`, `ext` | deterministic normal forms: move kernel-checked ℚ facts to ℝ, normalize ring expressions, function extensionality |
| `fin_cases`, `split_ifs`, `by_cases`, `cases`, `left`, `right`, `exfalso` | case splits over finite index types and the model's `if` branches |
| `omega` | the `absurd h (by omega)` side condition of exhaustive `Fin` matches (Presburger decision procedure, no search over lemmas) |
| `try`, `all_goals`, `any_goals`, `focus`, `skip`, `next`, `case` | combinators over a fixed step list |

`simp`, `simp only`, `dsimp`, `simpa`, `simp_all`, `field_simp`, `norm_num`, `push_cast`: every
name inside the `[ … ]` lemma list must be (a) in `REGISTERED_SIMP_LEMMAS` (Matrix/Fin/Pi
notation unfolding, ℚ→ℝ cast lemmas, ring identities, a few real-function facts, Nat simprocs,
two gnc_lean definitions), (b) declared in `lean/Dynacert` or `lean/Rumoca` (unfolding a library
definition is library application), (c) declared in this file or in a `Certs.*` file it imports,
or (d) a hypothesis bound in this file (or a projection of one, `hp.1`). Anything else is an
error. Extend the registry deliberately, in the script.

**Legacy** (warning; error under `--strict`). DynaCert 1's generated proofs use tactics that
search: they are kernel-checked like everything else, so they don't weaken soundness, but they
make the generated proof depend on heuristics rather than on data plus library wiring.

| Tactic | Uses in DynaCert 1 | Why legacy |
|---|---|---|
| `simp [..]` without `only` | 1407 | global simp set |
| `linarith` | 754 | Fourier–Motzkin certificate search |
| `simpa` | 369 | global simp set |
| `simp_all`, `field_simp` | 72 each | global simp set |
| `nlinarith` | 25 | products-of-hypotheses search |
| `first` | 17 | backtracking over alternatives |
| `positivity` | 1 | syntactic search for a positivity proof |

DynaCert 2 emitters should pass `--strict`. Everything else (`aesop`, `tauto`, `polyrith`,
`exact?`, `grind`, `bound`, `gcongr`, `decide` without `+kernel`, …) is an error.

### Tests

`python/tests/test_audit.py`: every DynaCert 1 file passes (skipped when `../dynacert/certs` is
absent; set `DYNACERT1_CERTS`); planted `native_decide`, `sorry`, `admit`, `axiom foo : False`,
`aesop`, `decide +native`, bare `decide`, `debug.skipKernelTC`, an unregistered simp lemma,
`#eval`, `macro`, `implemented_by`, `exact?`, `polyrith`, `tauto` inside a nested `by`,
`Lean.ofReduceBool`, a weakened `certified` statement, a redefined `Spec.Claim` and a meta
import are all flagged, both in a toy certificate and in a copy of DynaCert 1's `ClosedLoop`;
comments and strings mentioning `sorry` are not.

Limits: the audit is a reviewer's aid next to the kernel and `#print axioms`, not a Lean
parser. It finds tactic steps by layout (Lean's own rule: a step starts at the block's column),
so unusual formatting could hide a step inside what looks like a term continuation; the
generator's output is regular, and anything unsound would still need one of the forbidden
tokens or an axiom, which the token scan and `#print axioms` catch independently.
