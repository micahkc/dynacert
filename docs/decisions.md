# Decisions

These decisions were settled after the specification (2026-11-09). Numbers refer to the spec's open-decisions table and research items.

| # | Topic | Decision | Date |
|---|---|---|---|
| 5 | How spec blocks are recognized | By rumoca class provenance: each component's class of origin. **No annotations.** DynaCert accepts exactly the `DynaCert.Assume.*` and `DynaCert.Guarantee.*` classes. | 2026-11-18 |
| 7 | rumoca's output for DynaCert | Build on rumoca's `dynacert-lean` branch (Lean target, commit `36cf1a10f`), modifying rumoca as needed, starting with non-Real (String) parameters in spec blocks. | 2026-11-18 |
| 10 | sector and compose | Rebuild both on QCCert, the single quadratic-constraint certificate format with one soundness theorem. v1's compose proofs are not kept. | 2026-11-18 |
| R4 | What a spec may change on a block | Parameters only. Extending a block or redeclaring its internals is rejected, and block internals are `final`. | 2026-11-18 |
| R3 | Partial functions (√ of a possibly negative value) | The theorem proves that solutions never reach the edge of the domain. For example, Rdd2Hover's claim includes \|q_v(t)\| < 1 for all t. The certificate discharges this with one containment check of its invariant region. | 2026-11-18 |
| R3 | Algebraic variables | Substituted. Explicit algebraic equations are inlined, so the Lean plant is an ODE x' = f(x, w). A guarantee on an algebraic variable becomes an expression in x and w. | 2026-11-18 |
| R1–R5 | Who writes the research items | The developer drafts them as Lean definitions and proofs under the trust policy, with a design note each. The user reviews R1–R3 (the definitions that state the claim) before the claim generator is built on them. | 2026-11-18 |

## First end-to-end target: Rdd2Hover

The target is the simplified continuous RDD2 hover model (DynaCert 1's `examples/aerospace/Rdd2Hover.mo`), split into a plant file and a spec file:

- **Disturbances:** peak-bounded at 3 %, \|w_a,i\| ≤ 0.03 m/s² and \|w_ω,i\| ≤ 0.15 rad/s².
- **Guarantees:**

| Id | Output | Limit |
|---|---|---|
| RDD2-1 | e_x | 0.15 m |
| RDD2-2 | e_y | 0.15 m |
| RDD2-3 | e_z | 0.05 m |
| RDD2-4 | qx | 0.02 |
| RDD2-5 | qy | 0.02 |

For reference, DynaCert 1 proved e_x, e_y ≤ 0.101 m, e_z ≤ 0.033 m and qx, qy ≤ 0.014 at this level.

### Order of work

1. R1 and R2: Lean meaning of each spec block, and solutions in the almost-everywhere sense. **User review.**
2. R3: the expression tree, `eval` and the per-model agreement lemma, with √ and its domain. **User review.**
3. R4 and D14: rumoca provenance export and String parameters on `dynacert-lean`.
4. R5: QCCert and its soundness theorem; sector and compose on QCCert.
5. D15 and D16: the claim generator (`Spec.lean`) and emitters (`Cert.lean`).
6. Rdd2Hover through `dynacert prove`.
