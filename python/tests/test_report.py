"""D13: plain-language statements and the PDF report."""

from __future__ import annotations

import shutil
import sys
from pathlib import Path

import pytest

PY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PY))                                       # this checkout's dynacert
for _m in [m for m in sys.modules if m == "dynacert" or m.startswith("dynacert.")]:
    if str(PY) not in (getattr(sys.modules[_m], "__file__", "") or ""):
        del sys.modules[_m]

from dynacert import record  # noqa: E402
from dynacert.record import check, core, stubs  # noqa: E402
from dynacert.report import pdf, text as T  # noqa: E402
from dynacert.spec import sets  # noqa: E402

FIX = Path(__file__).parent / "fixtures" / "ClosedLoop"


@pytest.fixture
def rec(tmp_path):
    (tmp_path / "pyproject.toml").write_text('[project]\nversion = "2.0.0.test"\n')
    (tmp_path / "lean").mkdir()
    d = tmp_path / "ex"
    shutil.copytree(FIX, d)
    s = stubs.read_spec(d / "ClosedLoopTracking.mo")
    r = core.new(s, check.run(None, s, stubs.methods()), root=tmp_path)
    return record.apply_evidence(r, stubs.validate(s, n=3), n=3, seed=0, stub=True)


def test_plain_language_closedloop(rec):
    s = T.to_text(T.assumptions_sentence(rec))
    assert s.startswith("For every constant value of plant.c in [0.1, 0.3] (nominal 0.2)")
    assert "every initial state with plant.x(0) in [-0.1, 0.1] and plant.v(0) in [-0.1, 0.1]" \
        in s
    assert "every disturbance plant.d with |plant.d(t)| <= 1 for all t" in s
    assert "every continuous reference r = plant.x_ref" in s
    assert s.endswith("every solution of ClosedLoopTracking satisfies the guarantees below.")
    g = T.to_text(T.guarantee(rec["guarantees"][0], rec))
    assert g == "|e(t)| <= 1 for all t >= 0, where e = plant.x - ref.y[1]."


def test_every_block_kind_has_a_phrase():
    blocks = [sets.VaryingInterval("k", "p.k", 1, 2),
              sets.BallBounded("w", ("p.w1", "p.w2"), 0.5),
              sets.ReferenceEnvelope("env", "ref", (1, 2, 3)),
              sets.Interval("c", "p.c", 0, 1, 0.5)]
    phrases = [T.to_text(T.assumption(core.block(b))) for b in blocks]
    assert phrases[0] == "every time-varying p.k with p.k(t) in [1, 2] for all t"
    assert "||(p.w1, p.w2)(t)||_2 <= 0.5" in phrases[1]
    assert "|r^(2)(t)| <= 3" in phrases[2]
    r = {"spec": {"horizon": "5"}}
    for kind, rel in (("Upper", "y(t) <= 2"), ("Lower", "y(t) >= 2")):
        g = {"kind": kind, "name": "y", "target": "y", "limit": "2"}
        assert T.to_text(T.guarantee(g, r)) == f"{rel} for all t in [0, 5)."


def test_descriptions_from_the_model():
    class V:
        description = "Damping coefficient [N*s/m]"

    class M:
        def find(self, name):
            return V() if name == "plant.c" else None

    b = core.block(sets.Interval("c", "plant.c", 0.1, 0.3, 0.2), M())
    assert "plant.c (damping coefficient [N*s/m])" in T.to_text(T.assumption(b))


def test_numbers_and_escaping():
    assert T.num("1/10") == "0.1" and T.num("5649/6695") == "0.8438" and T.num("3") == "3"
    assert T.to_latex("`a_b` and $`x%`(t) \\le 1$") == \
        r"\texttt{a\_b} and $\texttt{x\%}(t) \le 1$"


def test_latex_has_the_required_sections(rec):
    tex = pdf.latex(rec, [], ["plant source changed"])
    for s in ("What is claimed", "Verdicts", "Methods", "Refusals and failures",
              "Provenance", "REQ-12", "Stub results", "Stale", "undecided"):
        assert s in tex


@pytest.mark.skipif(not shutil.which("pdflatex"), reason="pdflatex not installed")
def test_pdf_with_runs(rec, tmp_path):
    runs = tmp_path / "cert" / "runs"
    runs.mkdir(parents=True)
    (runs / "r1.csv").write_text('"time","e"\n0,0\n1,0.3\n2,-0.2\n')
    out = pdf.render(rec, tmp_path / "cert", tmp_path / "cert" / "report.pdf", keep_tex=True)
    assert out.read_bytes()[:4] == b"%PDF"
    assert "runs.pdf" in (tmp_path / "cert" / "report.tex").read_text()


def test_pdf_without_latex(rec, tmp_path, monkeypatch):
    monkeypatch.setattr(pdf.shutil, "which", lambda name: None)
    out = pdf.render(rec, tmp_path, tmp_path / "plain.pdf")
    assert out.read_bytes()[:4] == b"%PDF"
