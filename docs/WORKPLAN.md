# DynaCert 2.0 work plan: who owns what

Source: *DynaCert 2.0 Specification* (2026-11-09). This repo is the rewrite; the old repo
`../dynacert` (DynaCert 1) is the reference implementation and regression oracle. Read from it,
never write to it (except the flagship task, which adds example files there).

## Ownership (one agent per row; don't edit another row's paths, ask in your report instead)

| Package | Paths owned |
|---|---|
| D1 repo, Docker, local CI; carried-over Lean library; D8 audit | `lean/`, `Dockerfile`, `scripts/ci.sh`, `scripts/audit_cert.py`, `docs/lean.md`, `docs/reproducibility.md` |
| D2 Modelica library; D3 converter (retired, see `docs/conversion.md`); spec reader | `modelica/DynaCert/`, `python/dynacert/spec/read.py`, `examples/`, `docs/spec-library.md` |
| D5 certificate record; D6 CLI; D13 report | `python/dynacert/record/`, `python/dynacert/cli.py`, `python/dynacert/report/`, `docs/record.md` |
| D7 method contract and ported search code | `python/dynacert/methods/`, `python/dynacert/exact.py`, `docs/methods.md` |
| D4 validators | `python/dynacert/validate/`, `docs/validation.md` |
| D9 differential testing; D12 coverage run | `benchmarks/differential/`, `benchmarks/coverage/`, `docs/transcription.md` |
| D10 ARCH exporter and CORA/JuliaReach; D11 kernel scaling | `benchmarks/arch/`, `benchmarks/scaling/`, `docs/benchmarks.md` |

Shared and fixed (change only by agreement; additive fixes OK, say so in your report):
`python/dynacert/spec/sets.py` (spec data model, one class per semantics-table row),
`python/dynacert/methods/contract.py` (method contract), `python/dynacert/verdict.py` (margin
interval and verdict), `python/dynacert/model.py`, `lean.py`, `exact.py` (carried over from
DynaCert 1: Python model from rumoca's sympy export, Lean naming, exact rationals),
`pyproject.toml`, `scripts/lean-capped.sh`.
Tests go in `python/tests/test_<package>.py`, one file per owner. `python/tests/conftest.py` puts
this checkout first on `sys.path` (an installed DynaCert 1 package would shadow it otherwise).

## Rules for everyone

- Machine: 30 GB shared with the user's own simulations. Every `lake`/`lean` call goes through
  `scripts/lean-capped.sh` (global lock + 8 GB cap), so Lean builds run one at a time across
  all agents. Never kill processes you didn't start.
- Python: `/usr/bin/python3` (has the rumoca binding). pytest needs
  `PYTEST_DISABLE_PLUGIN_AUTOLOAD=1` (a ROS plugin breaks collection).
- rumoca: `~/.cargo/bin/rumoca`; DynaCert 1's pinned Lean-target binary is
  `../rumoca/lean_target/rumoca-dynacert-pinned` (env `DYNACERT_RUMOCA`).
- No hosted CI: "CI" is `scripts/ci.sh`, run locally or in the Docker image.
- Don't commit; the lead integrates and commits.
- Trust policy: kernel only; no `sorry`, `native_decide`; axioms limited to `propext`,
  `Classical.choice`, `Quot.sound`.
