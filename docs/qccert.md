# QCCert: the one certificate format behind lmi, sector, polytopic and compose

Package R5, decision 10 (option B). Lean sources: `lean/Dynacert/QC/`.

## What it is, in plain words

A certificate claims that every solution of the model stays inside a set and that the
guarantees hold there. Every QC method proves this the same way.

1. **Pick coordinates.** `z = L x - z₀`, rational `L` and `z₀`. For example, reorder the
   states, keep a subsystem's states, or shift an equilibrium to the origin.
2. **Rewrite the model in normal form on a region.** On the region the model reads

   `ż = (Σᵥ λᵥ Aᵥ) z + B ω`,   `λ` in the simplex,   `0 ≤ ζᵀ Mⱼ ζ` for `ζ = (z, ω)`.

   `ω` collects everything that is not linear in `z`:
   - disturbances `w_i`;
   - residuals of nonlinear terms, such as `(√(1-|q|²) - 1)·p` or `qy·r`;
   - interface signals from other subsystems.

   The *quadratic constraints* `Mⱼ` are what we know about `ω` on the region. A sector
   constraint says "`ωⱼ = δ · (q ⬝ ζ)` with `δ ∈ [ℓ, u]`". A norm bound
   `Σ b ω² ≤ Σ a z²` is another kind of constraint.
3. **Check one LMI per vertex**, all with the same `P`, multipliers `τⱼ ≥ 0`, rate `α > 0`,
   disturbance weights `γ ≥ 0` and supply weights `σ`:

   `-[[AᵥᵀP + PAᵥ + αP, PB], [BᵀP, 0]] + diag(0, γ) - Σⱼ τⱼ Mⱼ + Σᵢ σᵢ rᵢrᵢᵀ ⪰ 0`.

   Every matrix inequality is checked in exact rational arithmetic by the Lean kernel
   (`decide +kernel`) through a `DomWitness`: the matrix equals `Lᵀ diag(d) L` plus a
   diagonally dominant remainder, with `d ≥ 0`. This is v1's witness format.
4. **The LMI gives a dissipation inequality.** Wherever the constraints hold,
   `V̇ ≤ -α V + Σ γⱼ ωⱼ² + Σ σᵢ (rᵢ⬝ζ)²` for `V = zᵀ P z`. With peak bounds
   `|ωⱼ| ≤ δⱼ` and the budget `Σ γ δ² ≤ α ρ`, the sublevel set `{V ≤ ρ}` cannot be left
   while the trajectory is in the region. If the region contains a strictly larger level
   `{V ≤ ρ'}` (the *margin*, `ρ < ρ'`), a first-exit argument shows `{V ≤ ρ}` is invariant.
   It is then also the set where the domain and the guarantees are read.

"QC" stands for *quadratic constraint*. "QCCert" is the checked LMI of step 3
(`Dynacert.Normal.QCCert`, carried over from v1). **One format** means one soundness proof,
`Link.claimWith`. The methods differ only in the data they supply and in how much of the
normal form they use:

| Method | Blocks | Vertices | Constraints | Supply terms | Soundness theorem |
|---|---|---|---|---|---|
| `lmi` | 1 | 1 used | none (`c = 0`) | none | `QC.lmi_sound` |
| `sector` | 1 | 1 used | sector / diagonal | none | `QC.sector_sound` |
| `polytopic` | 1 | `v` | any | none | `QC.polytopic_sound` |
| `compose` | several members, each a sum of blocks | any | any | interface signals | `QC.compose_sound` (= `Link.claimWith`) |

## The data structures (`QC/Sound.lean`)

- **`Block n`**: one QCCert in coordinates `z = L x - z₀`.
  - Dimensions `N` (z), `r` (ω), `v` (vertices), `c` (constraints), `ks` (supply terms).
  - `L`, `z0`.
  - `D : Normal.QCData N r v c ks`, with fields `A, B, qc, γ, σ, r, P, α, τ`.
  - `C : Normal.QCCert D`: fields `hα, hτ, hγ, P_symm, lmi`, all `decide +kernel`.
  - `Ppsd : DomWitness D.P`.
  - Peak bounds `δ : Fin r → ℚ` for the components with `γⱼ ≠ 0`.
  - `src : Fin ks → ℕ`, the interface-signal id carried by each supply term.

  The block's storage is `Block.sto : Sem.Storage n`, R2's storage, so `Block.V x = zᵀ P z`.
- **`Storage n`**: one member, `V = Σ_b V_b`. It has:
  - blocks `B : Fin nb → Block n`, with `hα : ∀ b, (B b).D.α = α` and `α_pos : 0 < α`;
  - the signal count `Q`, with `src_lt : ∀ b l, (B b).src l < Q`;
  - the supply cancellation check
    `σ_ok : ∀ a : Fin Q, ∑ b, ∑ l, (if (B b).src l = a then (B b).D.σ l else 0) ≤ 0`;
  - `level`, `outer`, `level_lt : level < outer` (the margin);
  - `budget : ∑ b, (B b).budget ≤ α * level`, where `Block.budget = Σ γ δ²`.

  A one-block storage without supply terms is `Storage.ofBlock Bk hks level outer hlt hb`.
- `Region S x := ∀ i, (S i).V x ≤ (S i).outer`, where the normal form must hold.
- `Inner S x := ∀ i, (S i).V x ≤ (S i).level`, the certified invariant set.
- **`Link P S b`**: the per-model obligations, a `Prop`.
  - `init : ∀ p x₀, P.ParamsOk p → P.InitOk x₀ → Inner S x₀`
  - `normal : ∀ p x wv, P.ParamsOk p → InputsAt P wv → Region S x → ∀ i, (S i).Normal (P.model.rhs p x wv) x`
  - `dom : ∀ p x wv, P.ParamsOk p → Inner S x → P.model.Dom p x wv`
  - `guar : ∀ p x wv, P.ParamsOk p → Inner S x → ∀ j, (P.guar j).kind.Holds (b j) ((P.guar j).e.eval p x wv)`

  `Storage.Normal F x` holds when there are interface values `y : ℕ → ℝ` and, for every
  block, weights `wt` (simplex) and a residual `ω` with:
  - `L F = (Σ wt•A) z + B ω`;
  - `D.Holds z ω`, i.e. every constraint `0 ≤ ζᵀMⱼζ`;
  - `|ωⱼ| ≤ δⱼ` wherever `γⱼ ≠ 0`;
  - `rv (r l) ⬝ ζ = y (src l)` for every supply term.

  `Block.normal_of_vertex` turns a single-vertex `Block.Vertex` into `Block.Normal`.
  `InputsAt P wv` (`QC/Flow.lean`) is the pointwise form of the peak, range and ball
  assumptions. It holds at almost every instant (`inputsAt_ae`).

## The soundness theorems

All of them are proved once, with axioms `propext`, `Classical.choice` and `Quot.sound` only.

- `QC.members_invariant`: joint first exit for sums of quadratic storages. It is built from
  R2's storage identity (`Sem.Storage.sum_V_sub`) and family lemma (`Sem.family_le`).
- `QC.Link.claimWith : Link P S b → P.ClaimWith b`. This includes the domain conclusion.
- `QC.claim_of_link (hb : ∀ i, Kind.Within …) : Link P S b → P.Claim`. The `Within` check is
  `decide +kernel`; QC provides a `Decidable` instance for it.
- `QC.compose_sound : Link P S b → P.ClaimWith b`.
- `QC.polytopic_sound (hks : Bk.ks = 0) (hlt : level < outer) (hb : Bk.budget ≤ Bk.D.α * level) : PolytopicLink P Bk level outer b → P.ClaimWith b`.
- `QC.sector_sound hks hlt hb : SectorLink P Bk level outer b → P.ClaimWith b`. The `normal`
  obligation is `∃ i ω, L f = A i z + B ω ∧ D.Holds z ω ∧ peak bounds`.
- `QC.lmi_sound hks hlt hb : LmiLink P Bk level outer b → P.ClaimWith b`. It adds
  `no_qc : Bk.c = 0` and has no `Holds` obligation.

In the one-block links, `normal` assumes `Bk.V x ≤ outer`, and `dom`/`guar` assume
`Bk.V x ≤ level`.

**Why compose is circular and still sound.** Block `b` of member `i` treats signals from
other subsystems as components of its `ω`. The link proves peak bounds on them *on the
joint region* (every member below its outer level), by box bounds from the other members'
storages. `members_invariant` closes the circle by first exit: no member can be the first
to leave its level, because at that time every member is still strictly inside its outer
level. Interface signals can also be charged as supply terms instead (v1's Proposition 1).
The sender's term has weight `-σ`, the receiver's has weight `ρ ≤ σ`, and `σ_ok` checks that
the weights on each signal sum to `≤ 0`. Each member then stays a sum of small blocks
instead of one big LMI.

## Atom lemmas (`QC/Atoms.lean`) and init (`QC/Init.lean`)

Boxes: R2's `Sem.Storage.BoxCert` / `LinBound` certify per-state intervals on a block's
sublevel set.
- `Storage.inBox_of_block` lifts a block box to a member. It uses `V_b ≤ V`, from `Ppsd`.
- `mergeBox` / `inBox_mergeBox` combine boxes.
- `inBox_nil` is the empty box.
- `peakBox P` / `inBox_peakBox` give the input box from `P.peak` under `InputsAt`.
- Enclosures are R2's `Sem.Expr.range bx bw bp` (rational interval arithmetic) and
  `Expr.mem_range`.

| Fact | Lemma | Numeric side conditions (`decide +kernel`) |
|---|---|---|
| `lo ≤ e ≤ hi` | `eval_mem` | `e.range bx bw bp = some (lo, hi)` |
| `\|e\| ≤ d` (bounded channel; products, squares, polynomials) | `abs_eval_le` | range, `-d ≤ lo`, `hi ≤ d` |
| sector, `ωⱼ = δ (q⬝ζ)`, `δ ∈ [ℓ,u]` | `qcSector_of_gain` | — |
| sector, `ωⱼ = e·(q⬝ζ)`, `e` an `Expr` | `qcSector_of_range` | range, `ℓ ≤ lo`, `hi ≤ u` |
| sector, `ωⱼ = (√a - 1)(q⬝ζ)` | `qcSector_of_sqrt` | range of `a` = `(la, ha)`, `0 ≤ la`, `ℓ ≤ (la-1)/(1+la)`, `(ha-1)/2 ≤ u` |
| `\|√a - 1\| ≤ d`, `\|√a\| ≤ d` | `abs_sqrt_sub_one_le`, `abs_sqrt_le` | as above |
| sector, `ωⱼ = sin θ - θ`, `θ = q⬝ζ`, `\|θ\| ≤ a` | `qcSector_of_sin` | `ℓ ≤ -a²/6`, `0 ≤ u` |
| `\|cos θ - 1\| ≤ d`, `\|sin θ\| ≤ a` | `abs_cos_sub_one_le'`, `abs_sin_le'` | `a²/2 ≤ d` |
| `\|θ\| ≤ a` from an enclosure | `abs_le_of_range` | range |
| disturbance `\|w_j\| ≤ b` | `peak_le` | `(j, b) ∈ P.peak` |
| norm bound | `Normal.qcDiag_nonneg` (v1) | — |
| guarantee on a member | `Storage.guar_of_block` (R2's `LinBound.holds`) | `e.lin n = some (v, d)`, `LinOk` |
| domain | R2's `ODE.dom_of_domOk` | `P.model.domOk bx P.paramBox = true` |

The √ lemma is as tight as v1's: for `a = 1 - X` it gives `|√a - 1| ≤ X/(2-X)`.

Init:
- `Block.init_point`, `Storage.init_point`, `QC.init_point` (whole family): every state has a
  fixed start `a`, and `quad P (L a - z₀) ≤ level` is decided over ℚ.
- `InitCert P S`: S-procedure over `y = (1, x)` for a box of initial states. It has fields
  `μ ≥ 0`, `hbox`, and `psd : DomWitness (initMat S μ (initBox P))`. `InitCert.le` is its
  soundness lemma.

## What a generated `Cert.lean` must contain

1. `import Dynacert.QC.Methods`, `Dynacert.QC.Atoms`, `Dynacert.QC.Init` and the
   generated `Spec.lean`.
2. **Data definitions.** One `def blkK : Dynacert.QC.Block n` per block, with:
   - dimensions, `L`, `z0`;
   - `D := { A := ![…], B, qc := ![qcSector q j lo hi, …], γ, σ, r, P, α, τ }`;
   - `C := { hα := by decide +kernel, …, lmi := fun i => ⟨Lw, d, by decide +kernel, by decide +kernel⟩ }`;
   - `Ppsd`, `δ`, `src`.

   For compose, also one `def memI : Storage n` per member. Its proof fields are all
   `decide +kernel` (`fun b => by fin_cases b <;> rfl` for `hα`).
3. **PSD witnesses**: every `DomWitness` as rational `L`, `d`, closed by `decide +kernel`
   twice.
4. **Box and bound certificates**: `Sem.Storage.BoxCert` / `LinBound` values on block
   storages, at the outer level (for atoms) and at the level (for guarantees).
5. **The link theorem.** `theorem link : Dynacert.QC.Link problem ![mem0, …] b` (or
   `LmiLink` / `SectorLink`). In it:
   - `init`: `init_point` / `Block.init_point` / `InitCert.le`.
   - `normal`: `intro p x wv hp hw hr`. Get the boxes from `hr` (`inBox_of_block`,
     `inBox_mergeBox`, `inBox_peakBox hw`, `Problem.inBox_paramBox hp`). Then
     `refine ⟨y, fun b => ?_⟩`, `fin_cases b`, and give `wt`/`ω` explicitly.
     - The equation is `funext i; fin_cases i; simp only [problem, blk…, ODE.rhs, Expr.eval, get, Block.z_eq, toReal, mulVec, dotProduct, …]` then `ring` / `linear_combination`.
     - `Holds` is `intro j; fin_cases j` with one atom lemma per constraint.
     - The peak bounds come from `abs_eval_le` / `peak_le`.
     - The supply values are `simp only` + `ring`.
   - `dom`: `ODE.dom_of_domOk (by decide +kernel) hbox (Problem.inBox_paramBox hp) wv`.
   - `guar`: `fin_cases j` then `LinBound.holds` / `Storage.guar_of_block`.
6. `theorem certified : problem.Claim := problem.claim_of_claimWith (by decide +kernel) (compose_sound link)`.
   For a single block, use `lmi_sound rfl (by decide +kernel) (by decide +kernel) link`.

Practical rules, learned from `Examples.lean`:
- Declare blocks and members with **`abbrev`**, not `def`. Then `Fin blk.N`, `Fin blk.r`
  and the like reduce to literals for instance search and `simp`. Otherwise `Pi.add_apply`
  does not fire and numerals `0 : Fin blk.v` fail to elaborate. `Spec.lean`'s
  `def problem` can stay a `def`; unfold it with `simp only [problem]`.
- Give index literals with their literal type: `(i := (0 : Fin 1))`,
  `(b := (0 : Fin 1))`.
- Write vertex witnesses with `domWitnesses _ ![L₀, …] ![d₀, …] (by decide +kernel) (by decide +kernel)`.
  A `fun i => ⟨…, by decide +kernel⟩` puts a free variable into the goal, and `decide`
  rejects it.
- Qualify `Sem.get` and `Sem.Expr.eval` inside `simp only`. A bare `get` is ambiguous with
  `MonadState.get`.
- Give the numeric implicit arguments of the atom lemmas explicitly (`(la := …) (ha := …)`
  for `qcSector_of_sqrt`, `(d := …)` for `LinBound.holds`). `decide +kernel` cannot solve
  goals that contain metavariables.
- Normal-form equation recipe:
  `funext r; fin_cases r; simp only [problem, memI, Storage.ofBlock, Sem.ODE.rhs, Sem.Expr.eval, Sem.get, Block.z_eq, mulVec_toReal_apply, Pi.add_apply, Pi.sub_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.of_apply, rvec, Fin.isValue]`,
  then `norm_num`, then `ring`.

- In `compose`, prove each block's normal form as its own lemma about
  `blkK.Normal (problem.model.rhs p x wv) x y`. The interface bounds are hypotheses of that
  lemma. In the link, `fin_cases i` and then
  `exact ⟨y, fun b => by fin_cases b; exact normalK …⟩`. Unfolding
  `(![mem0, mem1] ⟨0, _⟩).B ⟨0, _⟩` with `simp` is fragile; `exact` up to defeq is not.
- Disturbance peak bounds: `exact peak_le hw (j := …) (b := …) (by decide +kernel)`.
  Components with `γⱼ = 0`: `exact absurd rfl hj`. Interface bounds: `Storage.abs_coord_le`
  / `Block.abs_coord_le` with a centred `LinBound`.

Tactics the wiring needs, all in the `scripts/audit_cert.py` CORE tier:
- `decide +kernel` for every rational check (plain `decide` gets stuck on ℚ);
- `simp only` with registered lemmas plus the generated file's own definitions and the
  `Dynacert` library (`Expr.eval`, `ODE.rhs`, `Sem.get`, `Block.z_eq`, `toReal`, …);
- `ring` / `linear_combination` for the normal-form equation;
- `norm_num` for cast cleanup;
- `exact`, `refine`, `intro`, `fin_cases`, `funext`, and library applications.

No `linarith`, `nlinarith` or `positivity` is needed: every inequality is either a library
lemma or a `decide +kernel` side condition.

A worked example in exactly this shape is `lean/Dynacert/QC/Examples.lean` (`certified1`,
and others below it).

## Statement changes

- 2026-11-18, first publication: `Storage` was a single QCCert with no supply terms, and
  `Link.dom` / `Link.guar` assumed `Region` (outer level). `QC.family_invariant` in
  `QC/Flow.lean` was a placeholder.
- 2026-11-18, revision (requests from emit):
  - The single storage is now `Block` (with supply terms, `Ppsd`, `src`). `Storage` is a sum
    of blocks with common `α`, `α_pos`, `Q`, `src_lt`, `σ_ok`.
  - `Link.dom` / `Link.guar` assume `Inner` (the levels), not the outer region.
  - `Link.init` concludes `Inner S x₀`.
  - The one-block links take `(Bk : Block n) (level outer : ℚ)` plus the side conditions
    `hks`, `hlt`, `hb` as arguments of `*_sound`.
  - `QC.family_invariant` was removed; the analytic step is `QC.members_invariant`, built on
    R2.

## Open issues

- R2's `Iv.sqrt` encloses `√y` by `[0, max 1 hi]`, too loose for gains such as
  `(√a - 1)·x·y` evaluated with `Expr.range`. `qcSector_of_sqrt` / `abs_sqrt_sub_one_le`
  cover the direct `(√a - 1)` gain at v1's tightness. A tighter `Iv.sqrt`,
  `[2ℓ/(1+ℓ), (1+u)/2]` for `ℓ ≥ 0`, would make nested √ gains tight as well. That is a
  request to sem (R2).
- R2's `sin`/`cos` enclosures are `[-1, 1]`. Use `qcSector_of_sin`,
  `abs_cos_sub_one_le'` and `abs_sin_le'` with `abs_le_of_range` for the argument.
- No polytopic or compose-with-supply-terms example yet. The supply-cancellation path
  (`σ_ok`, `Storage.coupling_nonpos`) is proved, but no concrete certificate has exercised it.
