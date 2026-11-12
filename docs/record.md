# Certificate record

Every `dynacert check` writes one machine-readable record per guarantee set (one spec model):
`certs/Certs/<SpecModel>/record.json`. `dynacert validate` adds evidence to it, and
`dynacert report` renders it. The schema is checked in at
`python/dynacert/record/schema.json` (JSON Schema 2020-12, id `dynacert.record/1`). Records are
checked against it on every write: with `jsonschema` when it is installed, else with a small
built-in validator that covers the keywords the schema uses.

Code: `python/dynacert/record/` (`core.py` assembly and schema check, `check.py` the portfolio
engine, `hashing.py` source hashes, `versions.py` version pins, `stubs.py` stand-ins).

## Fields

| Field | Content |
|---|---|
| `schema` | `"dynacert.record/1"` |
| `created`, `updated` | ISO 8601 times of the check run and of the last validation |
| `spec` | spec model, its source file (relative to the repo root), plant instance and class, horizon (`null` = every T), DynaCert library version, which reader produced the spec data (`dynacert.frontend`, `dynacert.spec.read`, or `stub`) |
| `theorem` | fully qualified Lean name and file; `built` is true only after a Lean build succeeded; `note` says why not |
| `assumptions` | the spec's assumption blocks as data (`kind` = the `sets` class name), with variable descriptions from the model when available. Untrusted: the claim is Spec.lean |
| `guarantees[]` | per guarantee: `id` (requirement ID), `kind` (Bound, Upper, Lower), target, limit, tolerance, `verdict`, `margin` {lo, hi}, `kept` candidate, `built` (every method whose result built), all `candidates`, `evidence` from validation |
| `methods[]` | every method the portfolio tried: `status` (refused, no candidate, not built, built, build failed, error, skipped), the `reason`, its bounds, theorem, search and kernel seconds, `stub` |
| `hashes` | `plant`, `spec`: sha256 plus the classes and files hashed and the names not hashed (`external`); `spec_lean`: the generated Spec.lean |
| `versions` | DynaCert (pyproject version + git commit), DynaCert Modelica library, rumoca, Lean, Mathlib, gnc_lean |
| `axioms` | the audited list for the final theorem; `audited: false` until the audit script (D8) runs |
| `times` | search and kernel seconds per method |
| `policy` | portfolio policy: `all` (default) or `first` |
| `validation` | runs `n`, `seed`, `stub` |

Numbers from the spec and bounds are exact rationals as strings (`"5649/6695"`, `"1"`); margins
and worst runs are floats.

## Verdicts and honesty rules

`margin` follows `dynacert.verdict`: lower end from the kept bound, upper end from the worst
run found. The record enforces:

- The lower end comes only from a bound whose **Lean build succeeded**. A candidate that was
  not built is still kept and shown, and its would-be lower end is recorded as
  `unchecked_margin_lo`, which no verdict reads. So "proved" needs a built theorem.
- A built candidate always beats an unbuilt one; among equals the tightest wins (smallest for
  Bound and Upper, largest for Lower).
- Stub methods and stub validators are marked `stub: true` wherever their numbers appear.

## Plant and spec hashes, staleness

A record is **stale** when the plant hash or the spec hash differs from the current sources
(`record.stale`). `dynacert report` refuses a stale record (exit 2) unless `--allow-stale`, and
`dynacert validate` then validates without a kept bound.

Both hashes are over Modelica *class text*, not whole files:

- **plant**: the plant class (the class the spec instantiates) and every class it uses,
  transitively;
- **spec**: the spec model and every class it uses (its envelope, ...), minus the plant's
  classes and minus the DynaCert library, which is identified by its version instead.

"Uses" means a class name in a type position: `extends X`, a component declaration `X x(...)`,
or a short class definition `model M = X`. Classes are looked up in the spec file, then in its
directory, then in `-I DIR` directories and `MODELICAPATH`. The digest covers, sorted, each
class's path relative to the repo root, its name and its source text (comments included).

Consequences: editing the spec cannot stale the plant even if both share a file; adding an
unrelated class to the plant's file stales nothing; editing a comment inside the plant class
does stale it. Names that resolve nowhere (Modelica Standard Library, Buildings) are listed in
`external` and are not hashed: a change there does not stale the record, and the record says
so. This is a lexical scanner; when rumoca's class provenance reaches the Python export it
should replace it, with the same meaning.

## Versions

Lean comes from `lean/lean-toolchain`; Mathlib and gnc_lean are the `rev`s of the `mathlib`
and `gnc` (or `gnc_lean`) packages in `lean/lake-manifest.json`. The library version is the
spec's own (`Spec.library_version`) or `version` in `modelica/DynaCert/package.mo`. rumoca is
`$DYNACERT_RUMOCA --version` or `rumoca --version`. A value that cannot be determined is
`null`, never guessed.

## What is not there yet

- No method emits Lean and there is no build step: `check` accepts a `builder` hook
  (`record.check.BuildResult`), and until it exists every candidate ends `not built` and every
  verdict is at best undecided.
- `axioms` stays unaudited until `scripts/audit_cert.py` (D8) writes into it.
- With several built methods there is no combined theorem yet; `theorem.note` says so.
