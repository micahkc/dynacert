# Command line

```
dynacert check    SPEC.mo [--policy all|first] [--methods A,B]
dynacert validate SPEC.mo [-n N] [--seed S]
dynacert report   SPEC.mo [-o FILE.pdf] [--allow-stale] [--keep-tex]
python -m dynacert ...      (same)
dynacert --version
```

Common options: `--model NAME` (default: the last model in the file), `--root DIR` (project;
default: the first ancestor of SPEC.mo with `pyproject.toml` and `lean/`, else SPEC.mo's
directory), `--out DIR` (certificate directory; default `<root>/certs/Certs/<Model>`),
`-I DIR` (extra Modelica search directory for hashing, repeatable), `--json`, `-q`, `--stubs`.

## Verbs

**check** loads the problem, runs the method portfolio cheapest first, emits and builds what
it can, and writes the record (`docs/record.md`). Portfolio policy (open decision 11):
`--policy all` (default, the recommendation) runs every applicable method and keeps the
tightest built bound per guarantee; `--policy first` stops once built results prove every
guarantee. A verdict is "proved" only after a Lean build succeeded; until the emitters and
the build step exist, results are recorded as `not built`.

**validate** runs the validators (`dynacert.validate.run(problem, kept=..., n=..., seed=...)`)
inside the assumption sets, compares against the record's kept bound, and writes each
guarantee's worst run into the record, which fills the upper end of the margin interval. If a
run exceeds a kept bound, it says so; for a built bound that is a soundness alarm. Without a
record (or with a stale one) it validates without a kept bound and writes a record with no
methods.

**report** renders the record as one PDF (`<out>/report.pdf`): assumptions and guarantees in
plain language with requirement IDs, the verdict table with margin intervals, a figure of
limits, candidate bounds and worst runs, simulated runs and counterexamples when present
(MA-HS-CSV files referenced by the record or in `<out>/runs/*.csv`), methods with refusals and
their reasons, and provenance (theorem, hashes, versions, axioms). LaTeX (`pdflatex`) when
installed, else a plain matplotlib PDF.

## Exit codes (DynaCert 1's)

| Code | Name | check | validate | report |
|---|---|---|---|---|
| 0 | `EXIT_OK` | every guarantee proved | no guarantee violated | PDF written |
| 1 | `EXIT_FAILED` | some guarantee not proved (undecided, violated, not built), or a method errored, or a load error | a guarantee violated, a built bound exceeded, or a load error | rendering failed |
| 2 | `EXIT_INFEASIBLE` | no method applies, none registered, or the spec reader is missing | no validators, or no guarantees | no record, or it is stale |
| 64 | `EXIT_USAGE` | bad arguments or missing SPEC.mo | same | same |

## While other packages are missing

The CLI uses the real parts when they import and says what is missing otherwise:

| Missing | Without `--stubs` | With `--stubs` |
|---|---|---|
| `dynacert.frontend` (D2) | falls back to `dynacert.spec.read.load` (spec only, no model) | same |
| `dynacert.spec.read` (D2) | exit 2, "spec reader is not available yet" | lexical stub reader (`record/stubs.py`) |
| registered methods (D7) | exit 2, "no methods registered yet" | `--stubs` always uses the stub portfolio |
| `dynacert.validate.run` (D4) | exit 2, "validators are not available yet" | stub validator |

`--stubs` replaces methods and validator by stand-ins: two methods that claim 0.95 and 0.8 of
each limit and one that always refuses, and a validator reporting half the limit as its worst
run. Everything they produce is marked `stub` in the record and the report carries a banner;
stubs never emit Lean, so they cannot make anything "proved". A real package that exists but
fails to import is reported as its own error, not hidden behind a fallback.

## Example

```
$ dynacert check examples/ClosedLoop/ClosedLoopTracking.mo --stubs
record: certs/Certs/ClosedLoopTracking/record.json
REQ-12: undecided  margin [n/a, n/a]  (kept 0.8 from stub-tight (not built) [stub])
$ dynacert validate examples/ClosedLoop/ClosedLoopTracking.mo --stubs -n 50
REQ-12: undecided  margin [n/a, +0.5]  (kept 0.8 from stub-tight (not built) [stub], worst run 0.5 [stub])
$ dynacert report examples/ClosedLoop/ClosedLoopTracking.mo
report: certs/Certs/ClosedLoopTracking/report.pdf
```
