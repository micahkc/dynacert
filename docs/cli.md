# Command line

DynaCert takes two Modelica files and the name of an analysis:

* the **plant**, an ordinary model, unmodified (`examples/aerospace/Rdd2Hover.mo`);
* the **spec**, one model that instantiates the plant and states what is assumed and what
  must be guaranteed, with `DynaCert.Assume.*` and `DynaCert.Guarantee.*` blocks
  (`examples/aerospace/Rdd2HoverSpec.mo`, docs/spec-library.md).

```modelica
model Rdd2HoverSpec
  DynaCert.Assume.PeakBounded gust[3](each bound = 0.03);
  DynaCert.Assume.PeakBounded torque[3](each bound = 0.15);
  Rdd2Hover plant;
  DynaCert.Guarantee.Bound ex(limit = 0.15, id = "RDD2-1");
  ...
equation
  plant.w_ax = gust[1].y;  ...
  ex.u = plant.e_x;  ...
end Rdd2HoverSpec;
```

```
dynacert prove    [PLANT.mo] SPEC.mo -o OUT     prove every guarantee
dynacert validate [PLANT.mo] SPEC.mo -o OUT     Monte Carlo + falsification, worst runs
dynacert report   [PLANT.mo] SPEC.mo -o OUT     OUT/report.pdf from the record
dynacert plot     OUT [--what runs|worst|both] [-o FILE.png]
dynacert maximize [PLANT.mo] SPEC.mo --scale BLOCK[,BLOCK] -o OUT
dynacert check    ...                           alias of prove
python -m dynacert ...                          the same
```

Without `PLANT.mo` the plant class is resolved from the spec's directory and `MODELICAPATH`.

DynaCert 2 needs rumoca's `dynacert-v2` build (docs/rumoca-dynacert-v2.md), never DynaCert 1's
installed rumoca 0.10.3. It is found next to this checkout (`../rumoca/rumoca-dynacert-v2`)
when nothing is set; otherwise set `DYNACERT_RUMOCA_V2=<rumoca-dynacert-v2 worktree>`, or the three
variables it stands for: `DYNACERT_RUMOCA` (CLI), `DYNACERT_TARGETS` (codegen targets, with
`dynacert_sem`) and `PYTHONPATH=<worktree>/target/dynacert-py` (binding with
`Model.provenance()`). Without them every verb that compiles Modelica stops with that message
(exit 2).
The spec model is the last model in `SPEC.mo` unless `--model NAME`.

## What OUT contains

`OUT` is a standalone Lean project. `cd OUT && lake build` re-checks the claim and the
certificate without the Python package.

| File | What it is |
|---|---|
| `Spec.lean` | the claim, generated from plant + spec only: `def problem : Dynacert.Sem.Problem n m k g`, with a docstring stating it in mathematics (Modelica names, requirement ids, domain conditions such as 1 − qx² − qy² − qz² > 0) |
| `Model.lean` | rumoca's lean-dae export of the plant: the readable shallow `<Plant>.Equations` |
| `Model/Sem.lean` | rumoca's `dynacert-sem` export: the deep `<Plant>.Sem.model : Dynacert.Sem.ODE n m k` and `<Plant>.Sem.agrees`, which proves it satisfies `<Plant>.Equations`. Spec.lean's model is this one (`theorem problem_model : problem.model = <Plant>.Sem.model := rfl`) |
| `Cert.lean` | the certificate of the method whose bound was kept, ending in `theorem certified : problem.Claim`; absent when nothing built |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the project: requires the `dynacert` Lean library |
| `record.json` | the certificate record (docs/record.md) |
| `report.pdf` | the report, with the figures of `dynacert plot` |
| `plots/` | `dynacert plot` output |
| `<Spec>Scaled.mo` | `maximize` only: the spec at the best level |
| `backend/rumoca/` | every intermediate rumoca file, listed in `backend/rumoca/README.txt`: flat Modelica and DAE of the spec, rumoca's class provenance and the blocks recognized from it (`provenance.json`), the dynacert-sem export (`sem/`: `<Plant>/Sem.lean`, `<Plant>.lean`, `Rumoca/Prelude.lean`), the problem model and its sympy-dae export |
| `backend/certs/` | each method's emitted Cert.lean, build log and `#print axioms` output |
| `backend/runs/` | Monte Carlo runs (MA-HS-CSV + JSON sidecar), `runs/worst/<id>.csv` the worst run per guarantee |
| `backend/falsify/<id>.csv` | the falsifier's optimized worst case per guarantee, disturbance signals included |
| `backend/counterexamples/` | runs that violate a guarantee or exceed a certified bound |
| `backend/maximize/` | each screened level's spec, and `levels.json` |

### The Lean library

By default OUT requires this checkout's `lean/` by path and sets `packagesDir` to
`lean/.lake/packages`, with a pre-written `lake-manifest.json`. `lake build` then **replays**
the library's build: it never clones or rebuilds Mathlib. This needs the library built
(`cd lean && lake exe cache get && ../scripts/lean-capped.sh lake build`); `dynacert prove`
checks for Mathlib's and the library's build directories and stops with that instruction if
they are missing. Options:

* `--lean DIR`: another built copy of the library;
* `--lean-git URL --lean-rev REV`: require the library from git (subdirectory `lean`) instead.
  Such an OUT is portable but needs `lake exe cache get` (and builds the library) on first use.

## Verbs

**prove** (alias **check**):

1. Claim: recognizes the spec blocks by class from rumoca's provenance records
   (`dynacert.claim.provenance`), takes the plant's ODE from rumoca's `dynacert-sem` export
   (`dynacert.claim.sem`), cross-checks it against its own substitution of the algebraic
   variables (they must agree exactly, `build.cross_check`), and writes `Spec.lean`.
   Parameters are rumoca's: every Real parameter of the plant, in declaration order, `(v, v)`
   at its exact value or the Interval's `(min, max)`; a parameter whose binding depends on an
   Interval-bound one is replaced by its binding (`bind_<name>`), and the model is then written
   out instead of referenced. A spec that DynaCert cannot state
   (an extended block, a guarantee that reads a disturbance, an implicit equation) stops here
   with the reason, exit 1.
2. Model: `Model.lean` and `Model/Sem.lean` from that export; raw files in
   `backend/rumoca/sem/`. rumoca's `Rumoca/*` modules must equal the library's.
3. Search: the method portfolio, cheapest first (`--policy all|first`, `--methods A,B`), on
   the untrusted Python model (`dynacert.frontend`).
4. Emit: each candidate goes to `dynacert.emit.emit(candidate, claim, model=...)`, which
   returns Cert.lean. Until that package exists every candidate is recorded as
   `not built` with the reason "undecided: no emitter".
5. Build: each emitted Cert.lean is built in OUT (capped) and its axioms printed; a build
   counts only with `propext`, `Classical.choice`, `Quot.sound`.
6. OUT/Cert.lean = the kept built certificate; a final `lake build` of OUT (`--no-build`
   skips it); `record.json`; `report.pdf`.

**validate** runs `dynacert.validate.run` inside the assumption sets (`-n`, `--seed`,
`--samples` runs kept as CSV) and merges each guarantee's worst run into the record. Runs go to
`backend/runs/`, the falsifier's worst case to `backend/falsify/`. A run above a built bound is
a soundness alarm (exit 1).

**report** renders `OUT/report.pdf` from the record (`--output FILE.pdf`, `--keep-tex`,
`--allow-stale`).

**plot** reads OUT only (no recomputation) and writes `OUT/plots/runs.png` and
`OUT/plots/worst.png` (or `-o FILE.png`; with `--what both`, `FILE_runs.png` and
`FILE_worst.png`):

* `runs`: each guaranteed output vs time, every Monte Carlo run as a thin line, the worst run
  highlighted, the limit (red, dashed) and the certified bound (blue; dotted when not built);
* `worst`: the disturbance signals the falsifier found vs time with their bounds, and the
  trajectory they produce vs the limit and the certified bound.

**maximize** `--scale BLOCK[,BLOCK]` finds the largest common factor s on the named Assume
blocks' bounds that still proves. Each level is a real spec file,
`model <Spec>Scaled extends <Spec>(gust(each bound = …), …)`, so the final claim comes from
plant + that file like any other. Scaled per block: PeakBounded `bound`, BallBounded `radius`,
ReferenceEnvelope `bounds`, VaryingInterval `min`/`max` about the midpoint, Interval and Box
`min`/`max` about `nominal`. Screening runs only the methods' search with exact rounding (no
Lean). It starts at s = 1, doubles or halves to a bracket within `[--min, --max]` (default
1/64 to 16), then bisects `--steps` times (default 6). The best level is then proved in full,
as `prove` does.

## Resource safety (built in)

The machine is shared, so the CLI caps itself:

* `prove`, `validate` and `maximize` re-run themselves under
  `systemd-run --user --scope -p MemoryMax=<--memory> -p MemorySwapMax=0 nice -n 10`
  (default `--memory 8G`; `--no-cap` disables it; skipped when there is no systemd user
  session).
* Every `lake`/`lean` call takes the machine-wide Lean lock (`flock ~/.cache/dynacert-lean.lock`,
  the same lock as `scripts/lean-capped.sh`) and runs under its own `MemoryMax=<--memory>` scope
  with `LEAN_NUM_THREADS=3`. Without systemd the lock, `nice` and the thread cap still apply,
  and the container's memory limit is the cap.
* A run killed at the cap is reported as such and never retried. `--timeout S` bounds each
  Lean build.

## Check modes (`--check`, prove / check / maximize)

| Mode | What checks the certificate | Verdict when the bound meets the limit | Axioms accepted |
|---|---|---|---|
| `kernel` (default) | `lake build` in OUT: every numeric fact by `decide +kernel` | `proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `native` | `lake build` with the same facts closed by `native_decide` (trusts Lean's compiler) | `proved (native)` | the above plus the axioms `native_decide` adds, read from `#print axioms` of a probe theorem (Lean 4.29: one `<decl>._native.native_decide.ax_<n>` per use) |
| `none` | no Lean build: the emitter's exact Python re-check of every fact (it refuses to emit a failing one) | `certified (not kernel-checked)` | none (nothing is built) |

Only `kernel` can give the verdict `proved`. Every mode writes OUT/Spec.lean and OUT/Cert.lean;
`none` writes the kernel form, so `--check kernel` or `cd OUT && lake build` checks it later.
The certificate is audited in every mode (`scripts/audit_cert.py --strict`, with
`--allow-native` for `native`, which accepts the tactic `native_decide` in certificate files
only). `record.json` keeps the mode in `theorem.check`, the audit line in `axioms.audit` and,
for `native`, the extra axioms in `axioms.native`; the CLI summary prints a `check:` line and
report.pdf shows the mode in a banner and in the claim table.

## Exit codes

Exit 0 for prove/check and maximize means every guarantee got the verdict of the requested
mode: `proved` (kernel), `proved (native)` (native) or `certified (not kernel-checked)` (none).

| Code | prove / check | validate | report | plot | maximize |
|---|---|---|---|---|---|
| 0 | every guarantee proved | no guarantee violated | PDF written | figures written | the best level proved |
| 1 | not every guarantee proved (undecided, not built, build failed), a method errored, the claim could not be stated, the library is not built | a guarantee violated, a built bound exceeded | rendering failed | | not proved, or no level screened |
| 2 | no method applies or none registered | no validators or no guarantees | no record, or stale | no record or no runs | `--scale` names a block that cannot be scaled |
| 64 | bad arguments or a missing file | same | same | same | same |

## Example (the tutorial's mass-spring-damper, `examples/tutorial`)

Progress goes to stderr, the result to stdout.

```
$ dynacert prove examples/tutorial/MassSpringDamper.mo examples/tutorial/MassSpringDamperSpec.mo -o out/msd
rumoca: rumoca 0.10.1 (dynacert-v2@36cf1a10f4+dirty, …/rumoca/rumoca-dynacert-v2)
MassSpringDamperSpec: claim about MassSpringDamper (2 states, 1 inputs, 5 parameters, 1 guarantees) -> out/msd/Spec.lean
5 method(s), policy all
lmi: Lean build of Cert.lean (capped at 8G)
lmi: Lean build ok in 30 s
lmi: built certified
polyhedral: candidate found, not built (emit not available: emit: method polyhedral has no emitter yet)
switched: refused: no if-expressions in the equations (not a switched model)
sector: refused: the closed loop is linear: no residual channels (use lmi)
compose: refused: the closed loop is linear: no residual channels (use lmi)
lake build of out/msd (capped at 8G)
MSD-1: proved  margin [+0.156, n/a]  (kept 0.8438 from lmi)
out: out/msd  (report.pdf, record.json, Cert.lean)
$ dynacert validate examples/tutorial/MassSpringDamper.mo examples/tutorial/MassSpringDamperSpec.mo -o out/msd
MSD-1: proved  margin [+0.156, +0.25]  (kept 0.8438 from lmi, worst run 0.7497)
out: out/msd  (report.pdf updated)
$ dynacert plot out/msd
plot: out/msd/plots/runs.png
plot: out/msd/plots/worst.png
report: out/msd/report.pdf (updated)
$ cd out/msd && lake build
Build completed successfully.
```

`backend/certs/lmi.axioms.log` holds `'certified' depends on axioms: [propext,
Classical.choice, Quot.sound]`; the record and the report show that list.
