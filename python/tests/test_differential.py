"""Differential harness (benchmarks/differential/run.py): one tiny model through rumoca and
OpenModelica, compared per variable. Skipped without omc or the rumoca binding."""

import importlib.util
import shutil
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
RUN = ROOT / "benchmarks" / "differential" / "run.py"

pytestmark = pytest.mark.skipif(shutil.which("omc") is None, reason="omc not installed")

MODEL = """model TinyForced
  parameter Real a = 2.0;
  input Real u;
  Real x(start = 1, fixed = true);
  Real y;
equation
  der(x) = -a*x + u;
  y = 3*x;
end TinyForced;
"""


@pytest.fixture(scope="module")
def run():
    pytest.importorskip("rumoca")
    spec = importlib.util.spec_from_file_location("diff_run", RUN)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["diff_run"] = mod
    spec.loader.exec_module(mod)
    return mod


def test_wrapper_binds_every_scalar_input(run):
    cls, src, sig = run.wrapper("P", [("u", []), ("d", [2])])
    assert cls == "DiffWrap_P"
    assert set(sig) == {"u", "d[1]", "d[2]"}
    assert "sys.d[2] = " in src and "P sys;" in src


def test_tiny_model_agrees(run, tmp_path):
    mo = tmp_path / "TinyForced.mo"
    mo.write_text(MODEL)
    case = run.Case("TinyForced", str(mo), "TinyForced", [], 2.0)
    res = run.run_case(case, timeout=120)
    assert res["status"] == "ok", res["failures"]
    assert {"sys.x", "sys.y", "sys.u"} <= set(res["variables"])
    assert res["worst"]["rel"] < 1e-4
    # x(t) is known in closed form only through u; check the tools against each other, and
    # that the comparison is not vacuous (y = 3x moves)
    assert res["variables"]["sys.y"]["peak"] > 1.0


def test_compare_detects_a_difference(run):
    a = {"time": [0.0, 1.0], "series": {"sys.x": [0.0, 1.0]}}
    b = {"time": [0.0, 1.0], "series": {"sys.x": [0.0, 1.1]}}
    v = run.compare(a, b, 1.0)["sys.x"]
    assert v["abs"] == pytest.approx(0.1)
    assert v["rel"] == pytest.approx(0.1 / 1.1)
