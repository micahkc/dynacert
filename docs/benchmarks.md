# Benchmarks: ARCH-COMP comparison (Q4) and kernel-check scaling (Q3)

Two benchmark packages, both run locally (no hosted CI). Both use DynaCert 1
(`../dynacert`) read-only as the reference implementation, because the 2.0 emitters do not
exist yet: its Python package is imported from `../dynacert/python` with
`DYNACERT_TIMINGS=0` (nothing is appended to `../dynacert/bench/timings.jsonl`), its `.lake`
oleans are put on `LEAN_PATH`, and nothing is written under `../dynacert`.

## D10: ARCH-COMP AFF comparison (`benchmarks/arch/`)

| file | role |
|---|---|
| `spaceex.py` | `LinearModel` (`x' = (A0 + sum theta_i A_i) x + B u + c`, `y = C x`, boxes for `x(0)`, `u(t)`, `theta`) to SpaceEx XML + `.cfg` (ARCH AFF style: `core_component` plus a `system` network; constant parameters `dynamics="const"` bounded in `initially`, time-varying ones and inputs bounded by the invariant, outputs as invariant equalities). `parse_xml` reads that subset back, and the published ARCH files. `affine_from_vertices` turns DynaCert 1 polytope vertices into the affine form. |
| `fetch.py` | downloads CORA (GitHub release `v2026.1.0`) into `tools/CORA`, the git-LFS matrices (`build.mat`, `iss.mat`, `heat5.mat`) into `tools/data`, copies the published SpaceEx files to `models/published/`, and writes `models/*.xml/.cfg` with the exporter. `--julia` instantiates `tools/jl`. |
| `benchmarks.py` | the benchmark set: model, initial/input sets, horizon, compared output. |
| `dc1.py` | DynaCert 1 as model source (certified linear examples via `pipeline.linear_problem`) and as bound (`methods/lti` search). |
| `cora_run.m`, `jr_run.jl` | the tool drivers; each reads `work/<name>.json` and writes `work/<name>.{cora,jr}.json`. |
| `run.py` | the one script: one MATLAB batch, one Julia process, then DynaCert, then `results.{json,md}`. |

    /usr/bin/python3 benchmarks/arch/fetch.py --julia      # once
    /usr/bin/python3 benchmarks/arch/run.py                # all benchmarks, all tools
    /usr/bin/python3 benchmarks/arch/run.py --tools cora --only HEAT01

Every tool run (one MATLAB process per benchmark, one Julia process, each DynaCert search)
goes through `scripts/lean-capped.sh -m 6G` (the machine-wide lock shared with Lean builds,
and a memory cap), with `timeout` inside the lock (30 min for tools, 20 min for DynaCert). An
OOM kill is recorded as "out of memory at 6G" for that benchmark and tool, never retried.

### Benchmarks

ARCH-COMP AFF (matrices from the published files shipped in CORA's ARCH repeatability
package; settings follow the ARCH reports and CORA's `examples/ARCHcompetition/linear`):

| name | n | inputs | horizon | compared quantity | ARCH spec |
|---|---|---|---|---|---|
| BLDF01 | 48 | u in [0.8, 1], time-varying | 20 | sup x25 | BDS01 <= 5.1e-3, BDU01 <= 4e-3 |
| BLDC01 | 49 | u constant (extra state) | 20 | sup x25 | same |
| ISSF01 | 270 | 3, time-varying | 20 | sup abs(y3) | ISS01 <= 7e-4, ISU01 <= 5e-4 |
| HEAT01 | 125 | none | 40 | sup centre temperature | <= 0.10369885 + 1e-4 |
| PLAN01 | 9 | u in [-9, 1]; A switches arbitrarily between two matrices | 20 | sup -x1 | x1 >= -50 (ARCH: to T = 50 and beyond) |

Own models (DynaCert 1 certified examples, `../dynacert/certs/Certs/<name>`): `ClosedLoop`
(n = 2), `TrainCouplerForce` (n = 4, output `F_c`), `CartRingUncertain` (n = 8, 4 constant
uncertain frictions, 16 vertices). Their certificate coordinates, disturbance bounds and output
rows come from DynaCert 1's `linear_problem`; the horizon is `10 / decay rate`.

### What is compared

* CORA and JuliaReach: the sup of the output (or of its absolute value) over the flowpipe on
  `[0, T]`, from support functions in direction `+-c` of each time-interval set. CORA:
  `reach` of `linearSys` with `linAlg = 'adaptive'` (error tolerance per benchmark), or
  `linParamSys` (matrix zonotope; `varParam` for PLAN01, `constParam` for CartRingUncertain).
  JuliaReach: `LGG09` with the template `+-c` (support functions only along the output, the
  ARCH JuliaReach setup), or `ASB07` on the interval-matrix hull of the parameter set.
  Times are the reach call only: CORA tic/toc, JuliaReach the second (warm) solve; the first
  solve (with compilation) is in `results.json` as `time_first_s`.
* DynaCert: the invariant ellipsoid of DynaCert 1's `lmi` method, an output bound for all
  `t >= 0` and every input signal in the box. ARCH inputs are not centred at 0, so the search
  runs on the deviation from the equilibrium of the centre input and adds `C x_e` (for PLAN01,
  whose two matrices have different equilibria, the input box is widened to `|u| <= 9`). For
  the DynaCert 1 models, the bound is the kernel-checked one from the certificate sidecar.
  The DynaCert time is the search with exact rounding and the rational PSD witnesses (what the
  Lean kernel later checks), without Lean. Where the exact search does not finish, the same
  bound from the floating-point SDP alone is shown, labelled "float SDP only": it is not a
  certificate and separates the method's conservatism from the cost of exactness.

So a DynaCert bound can only be larger than a tool's: it covers an infinite horizon with an
ellipsoid, the tools a finite one with zonotopes or support functions.

### Results

Full table: `benchmarks/arch/results.md` (data with per-run details in `results.json`).
Summary (2026-11-11; CORA v2026.1.0 in MATLAB R2026a, ReachabilityAnalysis 0.33.0 on Julia
1.12.5; times in seconds):

| benchmark | CORA bound (s) | JuliaReach bound (s) | DynaCert bound (s) | ARCH spec |
|---|---|---|---|---|
| BLDF01 | 5.31e-3 (4.5) | 4.57e-3 (0.026) | exact search timed out (20 min); float SDP only 2.40e-2 (932) | <= 5.1e-3 |
| BLDC01 | 5.30e-3 (2.4) | 4.54e-3 (0.022) | same problem as BLDF01 | <= 5.1e-3 |
| ISSF01 | not run (n = 270, memory rule) | 6.91e-4 (0.92) | SDP returned no solution | abs <= 7e-4 |
| HEAT01 | not run under the cap; an earlier uncapped run: 0.1037 (109) | 0.1038 (0.031) | exact search timed out | <= 0.10380 |
| PLAN01 | 44.9 (8.7) | 1.65e5 (diverges, interval-matrix hull) | 33.05 (1.0) | sup -x1 <= 50 |
| ClosedLoop | 0.762 (3.0) | 0.767 (0.001) | 0.8438 certified | |
| TrainCouplerForce | 147.6 (3.4) | 144.3 (0.001) | 305.2 certified | |
| CartRingUncertain | 0.540 (0.85) | 0.206 (0.34) | 0.3357 certified | |

Observations:

* Where it finishes, DynaCert's infinite-horizon ellipsoid bound is within 1.1x (ClosedLoop)
  to 2.1x (TrainCouplerForce) of the tools' finite-horizon bounds, and costs 0.4-4 s of
  search (plus the Lean check, see D11). For PLAN01 (arbitrary switching) it is *tighter*
  than CORA's matrix-zonotope result at T = 20 (33.05 vs 44.9) and JuliaReach's
  interval-matrix hull diverges; the steady state under u = -9 alone is x1 = -25.6, so
  33.05 is plausible. For CartRingUncertain, CORA's `constParam` run at zonotope order 10
  is looser (0.54) than DynaCert; JuliaReach's interval hull gives 0.21 on [0, 31.9].
* The ARCH instances with n >= 48 are out of reach for DynaCert 1's exact pipeline: on
  BLDF01 one step of the alpha grid takes 80 s of SDP (Clarabel) and 424 s for the exact
  rational LDL^T witness of the 49 x 49 LMI, whose denominators exceed 4300 digits (Python's
  int-to-str limit; DynaCert 1's emitter would fail there). The float-only bound is 4.7x the
  tools' bound: the ellipsoid itself is conservative for these lightly damped models. ISS
  (decay rate 0.003) gets no SDP solution at all with DynaCert 1's normalisation
  `P >= I`, `M <= -1e-6 I`.
* JuliaReach `LGG09` with output-only templates is two to three orders of magnitude faster
  than CORA here; JuliaReach's warm time excludes 5-20 s of first-call compilation
  (`time_first_s`).

What was not run, and why: CORA on ISSF01 and HEAT01 (CORA keeps every reachable set; at
n = 125-270 with fixed steps that does not fit the 6-8 GB per-run cap, and CORA's
`adaptive` mode is what blew up, below). A fixed `timeStep` (`standard`) is used for all
CORA runs: peak RSS was 1.0-1.2 GB each.

Incident (2026-11-11): CORA's `linAlg = 'adaptive'` with a tight absolute error
(`8.4e-4`) on `ClosedLoop` (n = 2, point initial set, T = 20) keeps refining the step and
storing sets: 1957 sets / 1.1 GB at T = 1, 9430 sets / 2.2 GB at T = 3. A capped run was
OOM-killed at 6 GB; an uncapped retry reached 21 GB and triggered a machine-wide OOM. Since
then every tool run goes through `scripts/lean-capped.sh` (lock + cap), one MATLAB process
per benchmark, an OOM kill is recorded as the result and never retried larger, and CORA
uses fixed steps.

## D11: kernel-check scaling (`benchmarks/scaling/`)

| file | role |
|---|---|
| `family.py` | the synthetic family as DynaCert 1 annotated Modelica: `chain(N)` (N carts in a line, PD to station, coupling springs, one gust on the last cart; n = 2N, one vertex; `stiffness_spread` sets the conditioning) and `ring(N, k)` (N identical carts on a closed track, first k frictions uncertain in [0.5, 1.5], 2^k vertices, a gust per cart; k = N is dihedral-symmetric). |
| `run.py` | per case: rumoca export (DynaCert 1's pinned binary), `linear_problem`, `lti_search` (SDP + exact rounding + PSD witnesses; symmetry reduction on/off), `emit_spec`/`emit_cert`, then `lean -o` of `Model`, `Spec`, `Cert` in `work/<case>/` with DynaCert 1's `LEAN_PATH`, plus a baseline file with only `Cert.lean`'s imports. Every Lean call goes through `scripts/lean-capped.sh -m 8G`, with `timeout` and `/usr/bin/time -v` inside the lock (so lock waits are not timed) and Lean's `-Dprofiler=true` cumulative profile. |
| `plot.py` | `scaling.png` / `scaling.pdf` from `results.json`. |

    /usr/bin/python3 benchmarks/scaling/run.py              # all sweeps; finished cases cached
    /usr/bin/python3 benchmarks/scaling/run.py --only chain --redo chain-N8
    /usr/bin/python3 benchmarks/scaling/plot.py

Sweeps: `chain` (n = 2..64), `vertices` (ring of 6, k = 0..6, no reduction), `ring-sym` and
`ring-nosym` (ring of N with all N frictions uncertain, N = 3..8, reduction on / off). A sweep
stops at the first case whose kernel check exceeds 600 s or the 8 GB cap: that case is the
scaling limit. Measured per case: export, search, emit, `Model+Spec` and `Cert` compile time,
baseline (imports only), peak RSS, `Cert.lean` bytes, witness count, non-zeros and denominator
sizes, and the Lean profile (`type checking` is the kernel).

### Results (2026-11-11, `benchmarks/scaling/results.json`, `scaling.png` / `scaling.pdf`)

Kernel = wall time of `lean -o Cert.lean` (elaboration plus kernel; the imports alone take
3-5 s). RSS is `/usr/bin/time`'s peak and includes Mathlib's mmapped oleans (about 6.1 GB
for the imports alone), which the 8 GB cgroup cap does not charge in full.

| case | n | vertices | search s | kernel s | Cert.lean | witness denominator digits |
|---|---|---|---|---|---|---|
| chain N = 1..6 | 2-12 | 1 | 1.1-2.8 | 4.8-20 | 7-134 kB | 52-1471 |
| chain N = 8 | 16 | 1 | 6.0 | 52 | 326 kB | 2396 |
| chain N = 10 | 20 | 1 | 21 | 70 | 700 kB | 3797 |
| chain N = 12 | 24 | 1 | 44 | 126 (heartbeats off) | 1.4 MB | 5441 |
| chain N = 14 | 28 | 1 | 93 | **OOM at 8 GB after 67 s** | 2.4 MB | 7289 |
| ring of 6, k = 0..5 | 12 | 1, 2, 4, 8, 16, 32 | 17, 9, 24, 118, 102, 140 | 36, 49, 69, 116, 235, 590 | 0.4-7.5 MB | ~1500 |
| ring of 6, k = 6 | 12 | 64 | 244 | **OOM at 8 GB** (heartbeat limit first) | 15.7 MB | 1557 |
| ring N = 3, 4, 5, with symmetry | 6-10 | 8, 16, 32 (4, 6, 8 orbits) | 1.6, 3.7, 28 | 17, 54, 280 | 74, 256, 644 kB | 289-608 |
| ring N = 3, 4, 5, without | 6-10 | 8, 16, 32 | 2.5, 9.7, 46 | 21, 75, 372 | 178, 962, 3986 kB | 379-1083 |
| ring N = 6, with / without symmetry | 12 | 64 (13 orbits) | 641 / 243 | **OOM at 8 GB** both | 2.2 / 15.7 MB | 1021 / 1557 |

Scaling limits under the 8 GB cap and 10 min: **n = 24 states with one vertex** (n = 28
OOM), and **32 vertices at n = 12** (590 s, at the time limit; 64 vertices OOM, with or
without symmetry reduction).

Where the time goes:

* Kernel time grows roughly linearly in the vertex count (each vertex is one PSD witness
  checked by `decide +kernel`) and roughly as n^2 along the chain (n = 8 to 24: 12 s to 126 s). Lean's profile puts
  35-75 % of it in `type checking` (the kernel; highest for one large witness), the rest mostly in `simp` and
  `instantiate metavars` around the large literal matrices.
* Witness denominators grow linearly with n (rational LDL^T of the LMI): about 220 digits
  per state, 5441 digits at n = 24. Beyond n of about 20 they pass Python's 4300-digit
  int-to-str limit, where DynaCert 1's emitter raises `ValueError` (the harness lifts the
  limit). On ARCH Building (n = 48), one exact witness took 424 s against 80 s for the SDP.
  Smaller witnesses (rounding P to fewer digits, diagonally dominant residual witnesses) are
  the obvious lever.
* Before memory or time, DynaCert 1 hits Lean's default `maxHeartbeats` (200000) in the
  *link* lemma `f_apply` (a `simp` over the dense `A`, or over the 64-term vertex-weighted
  sum): chain n = 24 and both 64-vertex rings. The harness then reruns with the heartbeat
  limit off, so the numbers above measure past that; the emitter as it stands fails there.
  Splitting `f_apply` and the per-vertex LMIs into separate declarations addresses both.
* Symmetry reduction cuts the certificate 3-6x (644 kB vs 4.0 MB at 32 vertices) and the
  search 1.6x, but kernel time only by 25 % (280 vs 372 s): every non-representative vertex
  still gets its witness by congruence (`PSDWitness.ofVertex`), with side conditions
  checked by `decide +kernel`. At 64 vertices the reduced search was slower (641 vs 243 s;
  13 orbit LMIs plus the congruence checks), and both OOM in Lean.

