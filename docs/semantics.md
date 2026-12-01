# What a DynaCert 2 certificate proves (R1–R3 design note)

This note is for review by the model owner. It explains, in plain terms, the Lean definitions
that state the claim: `lean/Dynacert/Sem/Expr.lean` (R3), `Model.lean` (R2) and `Spec.lean`
(R1). These three files are the *trusted* part of the system: you only need to read them, plus
the generated `Spec.lean` for a model, to know what was proved. All other Lean code (the library
lemmas in `Sem/Storage.lean`, `Invariance.lean`, `Output.lean`, `Domain.lean`, `Inputs.lean`,
the QC methods and the generated `Cert.lean`) is *checked* by Lean's kernel, so it does not need
to be trusted.

## Terms

| Term | Meaning here |
|---|---|
| state `x` | The vector of Modelica `der(...)` variables, `x : ℝ → ℝⁿ` (a function of time). |
| input `w` | Every signal the spec leaves free: disturbances, references, and so on. `w : ℝ → ℝᵐ`. |
| parameter `p` | A constant, `p ∈ ℝᵏ`. It is fixed by the plant or ranges over an `Interval`. |
| horizon `T` | The claim is about the time interval `[0, T]`, for every `T ≥ 0` (or every `T` up to `Horizon`). |
| almost every `t` ("a.e.") | Every `t` except a set of total length zero. Changing a signal at finitely many instants, or on any zero-length set, does not affect an a.e. statement. |
| measurable signal | A signal regular enough to integrate. Every signal an engineer writes down is measurable, including piecewise continuous, switching, sampled-and-held and noise realizations. The non-measurable ones need the axiom of choice to construct. |
| integrable on `[0, T]` | Measurable, with `∫₀ᵀ |f| < ∞`. A measurable signal bounded a.e. on `[0, T]` is integrable there. |
| domain | Where the model's formulas make sense: every `√` argument `> 0` and every divisor `≠ 0`. |

## The model (R2, R3)

rumoca turns the plant into an explicit ODE `ẋ = f(p, x, w)`. Each component `fᵢ` is a
formula (`Expr`) built from constants, states, inputs, parameters, `+ − × ÷`, powers, `√`, sin,
cos and exp. **Algebraic variables are substituted.** For example, Rdd2Hover's
`q0 = sqrt(1 - qx^2 - qy^2 - qz^2)` is inlined wherever `q0` appears. The Lean model is then a
plain ODE with no algebraic loop to trust. A guarantee on an algebraic variable becomes a
formula in `x`, `w` and `p`.

`eval` is total: Lean defines `√(negative) = 0` and `a / 0 = 0`. These values never matter,
because the claim includes **staying in the domain** (decision R3, below).

### Solutions in integral form

With inputs that are only measurable and bounded a.e., `x` need not have a derivative at every
instant. A step disturbance makes `ẋ` jump, and a noise realization has no derivative anywhere.
So `IsSolutionOn p w x T` asks for what the textbooks (Carathéodory) ask for:

1. `x` is continuous on `[0, T]`;
2. `t ↦ f(p, x(t), w(t))` is integrable on `[0, T]`;
3. `x(t) = x(0) + ∫₀ᵗ f(p, x(s), w(s)) ds` for every `t ∈ [0, T]`.

This is the same as "`x` is absolutely continuous and `ẋ = f` for almost every `t`", stated
without the extra notion. Every classical solution (with `ẋ = f` everywhere) is one of these.
The claim is about **every** solution that exists. Whether a solution exists, and how long it
lasts, is a separate question and not part of the claim (decision 4). If a solution exists on
`[0, T]`, it satisfies the guarantees there.

### Inputs

`InputsOk w T` requires each input coordinate to be measurable on `[0, T]` (decision 3,
"L∞ disturbances") and each input assumption to hold a.e. Values at isolated instants are
irrelevant, so a disturbance may switch, jump or be sampled-and-held.

## The spec blocks (R1)

`Problem` holds the plant `ODE` plus one entry per spec block. Its meaning on `[0, T]`, from the
table in `Sem/Spec.lean`:

| Block | Meaning |
|---|---|
| `Assume.Interval` | parameter `lo ≤ p ≤ hi` (a plant parameter fixed to `v` is `v ≤ p ≤ v`) |
| `Assume.VaryingInterval` | `lo ≤ w_j(t) ≤ hi` for a.e. `t` |
| `Assume.Box` | `lo ≤ x_i(0) ≤ hi` (a `fixed = true` start value `s` is `s ≤ x_i(0) ≤ s`) |
| `Assume.PeakBounded` | `|w_j(t)| ≤ b` for a.e. `t` |
| `Assume.BallBounded` | `Σ_{j∈J} w_j(t)² ≤ r²` for a.e. `t` |
| `Assume.Reference` | `w_{j₀}, …, w_{j_d}` are a signal and its derivatives: `w_{jₖ}(t) = w_{jₖ}(0) + ∫₀ᵗ w_{jₖ₊₁}` for every `t`, with the given start values |
| `Assume.ReferenceEnvelope` | `|w_{jₖ}(t)| ≤ bₖ` for a.e. `t` |
| `Guarantee.Bound` | `|e(t)| ≤ L` for **every** `t ∈ [0, T]` |
| `Guarantee.Upper` / `Lower` | `e(t) ≤ L` / `L ≤ e(t)` for every `t` |

Guarantees hold at every instant, not just a.e. That is meaningful because they are formulas in
the states, which are continuous. A guarantee may also read a Reference signal below its top
derivative (e.g. `x - x_ref`), since such a signal is itself an integral and so continuous. It
may not read any other input, because inputs are only pinned down a.e.

### The claim

`Problem.Claim` says: for every horizon `T` allowed by `Horizon`, every parameter `p` in its
ranges, every input `w` with `InputsOk w T`, and every solution `x` on `[0, T]` whose initial
state is in the `Box`/start values,

- at every `t ∈ [0, T]`, `(x(t), w(t))` is in the model's **domain**; and
- every guarantee holds at every `t ∈ [0, T]`.

`ClaimWith b` is the same with certified bounds `b` in place of the limits. `claim_of_claimWith`
turns tighter certified bounds into the claim.

### The domain condition (decision R3)

The claim includes "never at the edge of the domain". For Rdd2Hover, that means
`qx(t)² + qy(t)² + qz(t)² < 1` for all `t`, so `q0` is a real number and the quaternion stays
off the 180° flip. A certificate discharges this with one check (`Sem/Domain.lean`): the
invariant region found for the guarantees lies in a box, and on that box rational interval
arithmetic shows every `√` argument is positive and every divisor non-zero. Interval arithmetic
is computing with ranges, e.g. `[a, b] + [c, d] = [a + c, b + d]`. For Rdd2Hover, the box
`|qx|, |qy|, |qz| ≤ r` passes when `3r² < 1`. Inputs are not used in this check, because the
domain must hold at every `t` and inputs are bounded only a.e.

## What is outside the claim

- **Existence of solutions.** The claim covers every solution that exists. It does not say that
  one exists, or for how long. Finite escape before `T` simply means no solution on `[0, T]`.
- **Sampling and events.** The plant is a continuous-time ODE. Discrete-time controllers,
  `when` clauses, resets and zero-crossing events are not modelled. (Switching through `if`
  expressions is a separate method.)
- **The translation from Modelica.** rumoca produces the `Expr`s. The per-model agreement lemma
  (D14) relates them to rumoca's own Lean export, but the Modelica-to-ODE step itself is
  rumoca's.
- **Floating-point simulation.** Nothing in the claim refers to a simulator or a solver.

## The claims for the two first examples

### `examples/ClosedLoop/ClosedLoopTracking.mo`

After substituting `e`, `ev`, `u_ff` and `F`:

- states `x₀ = x`, `x₁ = v`; inputs `x_ref, v_ref, a_ref, d`; parameters `m, c, k, kp, kd`;
- `ẋ = v`,
  `v̇ = (m a_ref + c v_ref + k x_ref − kp (x − x_ref) − kd (v − v_ref) + d − c v − k x) / m`.

Spec values: `m = 1`, `k = 1`, `kp = 2`, `kd = 0.8` fixed; `0.1 ≤ c ≤ 0.3` (`Interval`);
`x(0), v(0) ∈ [−0.1, 0.1]` (`Box`); `|d(t)| ≤ 1` a.e. (`PeakBounded`); the `Reference` of order 2
gives `x_ref(t) = 0 + ∫₀ᵗ v_ref` and `v_ref(t) = 0 + ∫₀ᵗ a_ref` for every `t`.

**Claim (REQ-12).** For every `T ≥ 0`, every `c ∈ [0.1, 0.3]`, every measurable disturbance
with `|d| ≤ 1` a.e., every reference `(x_ref, v_ref, a_ref)` as above, and every solution with
`|x(0)|, |v(0)| ≤ 0.1`: for all `t ∈ [0, T]`, `|x(t) − x_ref(t)| ≤ 1.0`. The domain condition is
that the divisor `m = 1` is non-zero, which is immediate.

### RDD2 hover (`examples/aerospace/Rdd2Hover{,Spec}.mo`)

- 12 states `e_x, e_y, e_z, v_x, v_y, v_z, qx, qy, qz, p, q, r`. All start at 0 (`fixed = true`).
- 6 inputs `w_ax, w_ay, w_az` with `|w_a,i(t)| ≤ 0.03` m/s² a.e., and `w_p, w_q, w_r` with
  `|w_ω,i(t)| ≤ 0.15` rad/s² a.e.
- `q0 = √(1 − qx² − qy² − qz²)` and the other algebraic variables are inlined into the 12
  right-hand sides.

**Claim.** For every `T ≥ 0`, every measurable disturbance within those bounds, and every
solution starting at hover: for all `t ∈ [0, T]`,

- `qx(t)² + qy(t)² + qz(t)² < 1` (domain);
- `|e_x(t)| ≤ 0.15`, `|e_y(t)| ≤ 0.15`, `|e_z(t)| ≤ 0.05` (m) (RDD2-1…3);
- `|qx(t)| ≤ 0.02`, `|qy(t)| ≤ 0.02` (RDD2-4, 5).

## The R2 library (what certificates use)

| File | Main results |
|---|---|
| `Sem/Storage.lean` | `Storage` / `RStorage`: `V(x) = (Lx − z)ᵀP(Lx − z)`. **Storage identity** `V_sub`: along a solution, `V(x t) − V(x s) = ∫ₛᵗ rate(x, f)` with `rate = (Lf)ᵀP(Lx − z) + (Lx − z)ᵀP(Lf)`. Proved by showing each coordinate is absolutely continuous, then using Mathlib's fundamental theorem of calculus for absolutely continuous functions. Also `sum_V_sub`, `integrableOn_rate`, `IsSolutionOn.mono`, `sub_eq_integral`. |
| `Sem/Invariance.lean` | First exit: `le_of_integral_local`, `family_le` (several functions, mutual assume–guarantee), `scalar_le`; storage versions `Storage.invariant`, `Storage.invariant_family`; `family_invariant` (real data, in the shape used by `QC/Flow.lean`). Dissipation is needed only a.e. and only inside a region containing a **strictly larger** sublevel `{V ≤ b}`, `b > c`. Without that margin the statement is false: just after reaching the boundary, the state may leave a region that is exactly `{V ≤ c}`. |
| `Sem/Output.lean` | `Expr.lin` (affine-in-states recognizer) and `eval_of_lin`; `Storage.LinBound` (witness `v = Lᵀq`, `b²P − c qqᵀ ⪰ 0`) with `abs_sub_le`, `le`, `ge`, `coord_mem`, and `LinBound.holds` (a guarantee of any `Kind` from `V ≤ c` and a rational side condition `LinOk`). |
| `Sem/Domain.lean` | Interval enclosure `Expr.range bx bw bp` for any expression on state, input and parameter boxes (`mem_range`), the domain check `Expr.domOk` / `ODE.domOk` (`dom_of_domOk`), `Problem.paramBox`, `Problem.dom_along`, `Storage.BoxCert` (a box from a storage level). Checks are closed with `decide +kernel`. Plain `decide` does not reduce ℚ arithmetic. |
| `Sem/Inputs.lean` | `InputsOk.ae_peak/ae_range/ae_ball/ae_all` (all bounds at once, a.e.), `InputsOk.mono`, `AE.mono` (restrict to a prefix `[0, τ]`). |

## Statement changes

Changes after the statements were published (2026-11-18):

1. `Expr.range` takes an input box as well: `range (bx bw bp : List Iv)` (was `range bx bp`), so
   it gives bounds on any expression. `Expr.mem_range` gained the hypothesis
   `hw : InBox bw w`. `Expr.domOk` is unchanged and uses `range bx [] bp`, so domain checks
   never depend on input bounds.
2. Added (no existing statement changed): `RStorage` and its lemmas; `Storage.toR`,
   `V_toR`, `rate_toR`, `coord_apply`, `gradV`, `rate_eq_dot`; `IsSolutionOn.intervalIntegrable`;
   `acOn_const`, `acOn_sum`; `Sem.family_invariant`; `Expr.sum_single_mul`;
   `LinBound.dot_coord`; `Iv.mem_*` lemmas.

## Open points for the reviewer

1. **`RefOk` does not require the next derivative to be integrable.** If `w_{jₖ₊₁}` is not
   integrable on `[0, t]`, Lean's convention makes `∫₀ᵗ w_{jₖ₊₁} = 0`. The Reference block then
   allows a constant `w_{jₖ}` alongside an arbitrary `w_{jₖ₊₁}`. This makes the claim stronger
   (it covers more inputs), not weaker, but it can make a true engineering claim unprovable.
   For example, tracking-error dynamics need `ẋ_ref = v_ref` a.e. Suggested fix in `Spec.lean`:
   add `IntegrableOn (fun t => get (w t) js[d+1]!) (Icc 0 T)` to `RefOk`, or require it of
   every Reference input. A `ReferenceEnvelope` bound already implies it.
2. `Expr.NoInput`'s docstring says guarantees must be input-free. The claim generator allows
   Reference inputs below the top derivative (see above), and the docstring should say so.
   `Expr.lin` returns `none` for any input, so a guarantee such as `x − x_ref` needs the
   certificate to handle the reference explicitly (e.g. as an extra state, or by a
   tracking-error coordinate).
