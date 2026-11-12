"""D6: `dynacert check|validate|report`, exit codes, degrading while packages are missing."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

PY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PY))                                       # this checkout's dynacert
for _m in [m for m in sys.modules if m == "dynacert" or m.startswith("dynacert.")]:
    if str(PY) not in (getattr(sys.modules[_m], "__file__", "") or ""):
        del sys.modules[_m]

from dynacert import cli  # noqa: E402
from dynacert.record import stubs  # noqa: E402

FIX = Path(__file__).parent / "fixtures" / "ClosedLoop"
OK, FAILED, INFEASIBLE, USAGE = 0, 1, 2, 64


@pytest.fixture
def spec(tmp_path):
    (tmp_path / "pyproject.toml").write_text('[project]\nversion = "2.0.0.test"\n')
    (tmp_path / "lean").mkdir()
    d = tmp_path / "examples" / "ClosedLoop"
    shutil.copytree(FIX, d)
    return d / "ClosedLoopTracking.mo"


@pytest.fixture
def no_readers(monkeypatch):
    """The state before D2/D4 land, whatever is in the tree: no front end, no spec reader,
    no validators."""
    for m in ("dynacert.frontend", "dynacert.spec.read", "dynacert.validate"):
        monkeypatch.setitem(sys.modules, m, None)


def _rec(spec):
    return json.loads((spec.parents[2] / "certs" / "Certs" / "ClosedLoopTracking" /
                       "record.json").read_text())


def test_exit_codes_match_dynacert_1():
    assert (cli.EXIT_OK, cli.EXIT_FAILED, cli.EXIT_INFEASIBLE, cli.EXIT_USAGE) == (0, 1, 2, 64)


def test_all_three_verbs_end_to_end_with_stubs(spec, no_readers, capsys):
    assert cli.main(["check", str(spec), "--stubs", "-q"]) == FAILED     # nothing proved
    rec = _rec(spec)
    assert rec["guarantees"][0]["verdict"] == "undecided"
    assert rec["spec"]["reader"] == "stub" and rec["theorem"]["built"] is False
    assert cli.main(["validate", str(spec), "--stubs", "-q", "-n", "5", "--seed", "1"]) == OK
    rec = _rec(spec)
    assert rec["guarantees"][0]["margin"]["hi"] == pytest.approx(0.5)
    assert rec["guarantees"][0]["kept"]["method"] == "stub-tight"      # check's result kept
    assert rec["validation"]["n"] == 5
    assert cli.main(["report", str(spec), "-q"]) == OK
    pdf = spec.parents[2] / "certs" / "Certs" / "ClosedLoopTracking" / "report.pdf"
    assert pdf.read_bytes()[:4] == b"%PDF"
    out = capsys.readouterr().out
    assert "REQ-12: undecided" in out and "report:" in out


def test_degrades_without_reader_or_validators(spec, no_readers, capsys):
    assert cli.main(["check", str(spec)]) == INFEASIBLE
    assert "spec reader is not available yet" in capsys.readouterr().err
    assert cli.main(["validate", str(spec)]) == INFEASIBLE
    assert "--stubs" in capsys.readouterr().err


def test_validate_without_validators_after_stub_reader(spec, no_readers, monkeypatch,
                                                       capsys):
    monkeypatch.setattr(cli, "load_problem",
                        lambda p, m, s, say: cli.Problem(None, stubs.read_spec(p, m), "stub"))
    assert cli.main(["validate", str(spec)]) == INFEASIBLE
    assert "dynacert.validate" in capsys.readouterr().err


def test_report_needs_a_current_record(spec, no_readers, capsys):
    assert cli.main(["report", str(spec)]) == INFEASIBLE
    assert "run `dynacert check" in capsys.readouterr().err
    assert cli.main(["check", str(spec), "--stubs", "-q"]) == FAILED
    plant = spec.parent / "ClosedLoop.mo"
    plant.write_text(plant.read_text().replace("kd = 0.8", "kd = 0.9"))
    assert cli.main(["report", str(spec)]) == INFEASIBLE
    assert "stale" in capsys.readouterr().err
    assert cli.main(["report", str(spec), "--allow-stale", "-q", "-o",
                     str(spec.parent / "r.pdf")]) == OK
    assert (spec.parent / "r.pdf").is_file()


def test_validate_violation_fails(spec, no_readers, monkeypatch):
    real = stubs.validate
    monkeypatch.setattr(stubs, "validate", lambda s, **k: real(s, **k, factor=1.2))
    assert cli.main(["check", str(spec), "--stubs", "-q"]) == FAILED
    assert cli.main(["validate", str(spec), "--stubs", "-q"]) == FAILED
    assert _rec(spec)["guarantees"][0]["verdict"] == "violated"


def test_validate_without_check_writes_a_record(spec, no_readers):
    assert cli.main(["validate", str(spec), "--stubs", "-q"]) == OK
    rec = _rec(spec)
    assert rec["methods"] == [] and rec["guarantees"][0]["kept"] is None
    assert rec["guarantees"][0]["evidence"]["worst"] == pytest.approx(0.5)


def test_check_policy_methods_and_json(spec, no_readers, capsys):
    assert cli.main(["check", str(spec), "--stubs", "--json", "--methods", "stub-refuses"]) \
        == INFEASIBLE                                             # every method refused
    out = json.loads(capsys.readouterr().out)
    assert out["verb"] == "check" and out["record_data"]["methods"][0]["status"] == "refused"
    assert cli.main(["check", str(spec), "--stubs", "--methods", "lmi"]) == FAILED
    assert "unknown method" in capsys.readouterr().err
    assert cli.main(["check", str(spec), "--stubs", "-q", "--policy", "first"]) == FAILED
    assert _rec(spec)["policy"] == "first"


def test_out_dir_and_model_option(spec, no_readers, tmp_path):
    out = tmp_path / "elsewhere"
    assert cli.main(["check", str(spec), "--stubs", "-q", "--out", str(out),
                     "--model", "ClosedLoopTracking"]) == FAILED
    assert (out / "record.json").is_file()
    assert cli.main(["check", str(spec), "--stubs", "-q", "--model", "Nope"]) == FAILED


def test_usage_errors(spec):
    assert cli.main([]) == USAGE
    assert cli.main(["frobnicate", str(spec)]) == USAGE
    assert cli.main(["check"]) == USAGE
    assert cli.main(["check", str(spec), "--policy", "best"]) == USAGE
    assert cli.main(["check", str(spec.parent / "missing.mo")]) == USAGE


def test_python_dash_m(spec):
    r = subprocess.run([sys.executable, "-m", "dynacert", "--version"], cwd=PY,
                       capture_output=True, text=True, timeout=60)
    assert r.returncode == 0 and r.stdout.startswith("dynacert 2.")
    r = subprocess.run([sys.executable, "-m", "dynacert", "report", str(spec)], cwd=PY,
                       capture_output=True, text=True, timeout=60)
    assert r.returncode == INFEASIBLE and "no record" in r.stderr
