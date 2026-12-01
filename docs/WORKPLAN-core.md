# Work plan: the trusted core (R1–R5, D14–D16)

**Goal:** `dynacert prove Rdd2Hover.mo Rdd2HoverSpec.mo -o out/` writes a standalone Lean project. In it, `lake build` checks `Cert.certified : problem.Claim` under the trust policy (no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound` only).

Decisions are in `docs/decisions.md`. Machine and other rules from `docs/WORKPLAN.md` still apply, in particular:

- Every `lake` or `lean` call goes through `scripts/lean-capped.sh`.
- Every other heavy process (cargo, solvers, simulations) runs under `systemd-run --user --scope -p MemoryMax=… -p MemorySwapMax=0`.
- A process killed for memory is the result. Never rerun it uncapped.
- Use `/usr/bin/python3` with `PYTEST_DISABLE_PLUGIN_AUTOLOAD=1`.
- Don't commit.

## The fixed interface (written by the lead; change only by asking the lead)

`lean/Dynacert/Sem/` holds the claim's semantics, which are trusted:

| File | Contents |
|---|---|
| `Expr.lean` (R3) | The expression tree `Expr` (const ℚ, state/input/param by ℕ index, `+ − × ÷`, neg, `^ℕ`, `√`, sin, cos, exp); `eval`; `Dom` (√ argument > 0, divisor ≠ 0); `WF`; `NoInput` |
| `Model.lean` (R2) | `ODE n m k` (`f : Fin n → Expr`); `rhs`; `Dom`; `IsSolutionOn p w x T` in integral form (continuous on `[0,T]`, integrable right-hand side, `x t = x 0 + ∫₀ᵗ f`) |
| `Spec.lean` (R1) | `Problem n m k g` (model, parameter ranges, initial box, peak/range/ball/ref input assumptions, guarantees, horizon); `InputsOk` (measurable, bounds a.e.); `ClaimWith b`; `Claim`; `claim_of_claimWith` |

A generated `Spec.lean` contains `def problem : Dynacert.Sem.Problem n m k g := …` and nothing else that is trusted. A generated `Cert.lean` must end in `theorem certified : problem.Claim`.

## Packages

| Id | Owner | Delivers | Needs |
|---|---|---|---|
| R2 | agent `sem` | `lean/Dynacert/Sem/{Storage,Invariance,Output}.lean`; `docs/semantics.md` (R1–R3 design note) | interface |
| R5 | agent `qccert` | `lean/Dynacert/QC/…`: QCCert on `Sem`, atoms, sector and compose on QCCert, one soundness theorem per method into `Problem.ClaimWith` | R2 statements |
| D16 | agent `emit` | `python/dynacert/emit/`: `Cert.lean` from a method `Candidate` and a `Problem`; registered methods' `emit` | R5 statements |
| D14 | agent `rumoca` | rumoca worktree `../rumoca/rumoca-dynacert-v2` (branch `dynacert-v2` from `dynacert-lean`): non-Real parameters, class-provenance export, the `Sem.ODE` deep target, per-model agreement lemma | interface |
| D15 | agent `claim` | `python/dynacert/claim/`: plant + spec → `Problem` → `Spec.lean`, with recognition by provenance; CLI `prove`/`maximize`, standalone `out/`, built-in caps; `examples/aerospace/Rdd2Hover{,Spec}.mo` | D14 (temporary stand-in allowed, never annotations) |
| — | lead | integration: Rdd2Hover end to end, final audit, report | all |

**Statements first.** R2 and R5 publish their theorem statements early, with `sorry` as a temporary placeholder, so downstream agents can build against them. These files open with `-- STATEMENTS PUBLISHED`. A statement's name or signature is changed only after telling the agents that depend on it, through the lead. Nothing ships containing `sorry`.
