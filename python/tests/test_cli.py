"""The CLI: `dynacert prove|check|validate|report|plot|maximize`, the standalone OUT project,
exit codes."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import pytest

W = Path("/home/micah/Research/development/rumoca/rumoca-dynacert-up")
os.environ.setdefault("DYNACERT_RUMOCA_V2", str(W))
if not (Path(os.environ["DYNACERT_RUMOCA_V2"]) / "target" / "dynacert-py").is_dir():
    pytest.skip("needs DynaCert 2's rumoca build (DYNACERT_RUMOCA_V2)", allow_module_level=True)

from dynacert import cli
from dynacert.claim import maximize as mx
from dynacert.claim import project

PY = Path(__file__).resolve().parents[1]
REPO = PY.parent
# The tutorial's mass-spring-damper. (ClosedLoopTracking needs rumoca's flat-modelica of
# for-equations, which the dynacert-v2 build cannot render yet.)
FIX = REPO / "examples" / "tutorial"
PLANT, SPEC, MODEL = "MassSpringDamper.mo", "MassSpringDamperSpec.mo", "MassSpringDamperSpec"
OK, FAILED, INFEASIBLE, USAGE = 0, 1, 2, 64


@pytest.fixture
def ex(tmp_path):
    d = tmp_path / "tutorial"
    shutil.copytree(FIX, d)
    return d


def _args(ex, out, *more):
    return [str(ex / PLANT), str(ex / SPEC), "-o", str(out),
            "-q", *more]


def test_exit_codes():
    assert (cli.EXIT_OK, cli.EXIT_FAILED, cli.EXIT_INFEASIBLE, cli.EXIT_USAGE) == (0, 1, 2, 64)


def test_prove_writes_a_standalone_project(ex, tmp_path, capsys):
    out = tmp_path / "out"
    assert cli.main(["prove", *_args(ex, out, "--stubs", "--no-build")]) == FAILED
    for f in ("Spec.lean", "Model.lean", "lakefile.toml", "lake-manifest.json",
              "lean-toolchain", "record.json", "report.pdf"):
        assert (out / f).is_file(), f
    assert not (out / "Cert.lean").exists()                     # nothing built
    lf = (out / "lakefile.toml").read_text()
    assert 'name = "dynacert"' in lf and f'path = "{REPO / "lean"}"' in lf
    assert "packagesDir" in lf and 'defaultTargets = ["Spec", "Model"]' in lf
    man = json.loads((out / "lake-manifest.json").read_text())
    assert man["packages"][0] == {**man["packages"][0], "type": "path", "name": "dynacert"}
    assert {p["name"] for p in man["packages"]} >= {"mathlib", "gnc"}
    rec = json.loads((out / "record.json").read_text())
    assert rec["spec"]["reader"] == "dynacert.claim (rumoca provenance)"
    assert rec["hashes"]["spec_lean"]["sha256"]
    spec = (out / "Spec.lean").read_text()
    assert "def problem : Dynacert.Sem.Problem 2 1 5 1" in spec and "import Model.Sem" in spec
    assert "theorem problem_model : problem.model = MassSpringDamper.Sem.model := rfl" in spec
    assert "import Model\n" in (out / "Model" / "Sem.lean").read_text()
    assert "theorem agrees" in (out / "Model" / "Sem.lean").read_text()
    rm = out / "backend" / "rumoca"
    for f in ("README.txt", "provenance.json", f"flat/{MODEL}.flat.mo", f"flat/{MODEL}.dae.json",
              "sem/MassSpringDamper/Sem.lean", "sem/MassSpringDamper.lean",
              "sem/Rumoca/Prelude.lean", f"sympy/{MODEL}_problem.mo"):
        assert (rm / f).exists(), f
        assert f.split("/")[-1] in (rm / "README.txt").read_text() or f == "README.txt"
    prov = json.loads((rm / "provenance.json").read_text())
    assert prov["recognizer"] == "rumoca provenance"
    assert {b["class"] for b in prov["blocks"]} == {"DynaCert.Assume.PeakBounded",
                                                    "DynaCert.Guarantee.Bound"}
    assert "MSD-1: undecided" in capsys.readouterr().out


def test_missing_rumoca_is_reported(ex, tmp_path, monkeypatch, capsys):
    from dynacert.claim import rumoca_env
    monkeypatch.setattr(rumoca_env, "_done", None)
    monkeypatch.setenv("DYNACERT_RUMOCA_V2", str(tmp_path / "nowhere"))
    monkeypatch.delenv("DYNACERT_RUMOCA", raising=False)
    monkeypatch.delenv("DYNACERT_TARGETS", raising=False)
    assert cli.main(["prove", *_args(ex, tmp_path / "o", "--no-build")]) == INFEASIBLE
    assert "DYNACERT_RUMOCA_V2" in capsys.readouterr().err


def test_without_emitter_candidates_are_undecided(ex, tmp_path, monkeypatch, capsys):
    from dynacert.methods import contract

    class M:
        name, cost = "fake", 1

        def applies(self, model, spec):
            return contract.YES

        def search(self, model, spec):
            return contract.Candidate("fake", {"MSD-1": F(1, 2)})

        def emit(self, *a):
            raise AssertionError("not called")

    monkeypatch.setattr(cli, "portfolio", lambda s, o, say: [M()])
    monkeypatch.setattr(cli, "emitter", lambda: None)
    out = tmp_path / "out"
    assert cli.main(["check", *_args(ex, out, "--no-build", "--json")]) == FAILED
    rec = json.loads(capsys.readouterr().out)["record_data"]
    m = rec["methods"][0]
    assert m["status"] == "not built" and cli.NO_EMITTER in m["reason"]
    assert rec["theorem"]["note"] == cli.NO_EMITTER
    assert rec["guarantees"][0]["verdict"] == "undecided"


def test_emitter_is_called_and_built(ex, tmp_path, monkeypatch, capsys):
    """With an emitter the text goes to OUT/Cert.lean and through the capped build."""
    from dynacert.methods import contract
    from dynacert.record import check

    class M:
        name, cost = "fake", 1

        def applies(self, model, spec):
            return contract.YES

        def search(self, model, spec):
            return contract.Candidate("fake", {"MSD-1": F(1, 2)})

    seen = {}

    def emit(cand, claim, model=None, spec=None):
        seen["claim"] = claim
        return "import Spec\ntheorem certified : problem.Claim := by exact placeholder\n"

    def fake_builder(out, lib, memory, say, timeout, mode="kernel"):
        def b(text, method, spec):
            (out / "Cert.lean").write_text(text)
            (out / "backend" / "certs").mkdir(parents=True, exist_ok=True)
            (out / "backend" / "certs" / f"{method}.lean").write_text(text)
            return check.BuildResult(True, theorem="certified", file=str(out / "Cert.lean"))
        return b

    monkeypatch.setattr(cli, "portfolio", lambda s, o, say: [M()])
    monkeypatch.setattr(cli, "emitter", lambda: emit)
    monkeypatch.setattr(cli, "make_builder", fake_builder)
    out = tmp_path / "out"
    assert cli.main(["prove", *_args(ex, out, "--no-build")]) == OK
    assert seen["claim"].problem.g == 1
    assert (out / "Cert.lean").is_file()
    assert '"Cert"' in (out / "lakefile.toml").read_text()


def test_prove_with_spec_only_resolves_the_plant(ex, tmp_path):
    out = tmp_path / "out"
    assert cli.main(["prove", str(ex / SPEC), "-o", str(out), "-q",
                     "--stubs", "--no-build"]) == FAILED
    assert (out / "Spec.lean").is_file()


def test_missing_library_build_fails_clearly(ex, tmp_path, capsys):
    empty = tmp_path / "lean"
    empty.mkdir()
    assert cli.main(["prove", *_args(ex, tmp_path / "o", "--stubs", "--lean",
                                     str(empty))]) == FAILED
    err = capsys.readouterr().err
    assert "would clone or rebuild Mathlib" in err and "lake exe cache get" in err


def test_bad_claim_fails(ex, tmp_path, capsys):
    (ex / "Bad.mo").write_text(
        "block MyPeak\n  extends DynaCert.Assume.PeakBounded(bound = 2);\nend MyPeak;\n"
        "model Bad\n  MyPeak d;\n  MassSpringDamper plant;\n"
        "  DynaCert.Guarantee.Bound e(limit = 1, id = \"X\");\n"
        "equation\n  plant.d = d.y;\n  e.u = plant.x;\nend Bad;\n")
    assert cli.main(["prove", str(ex / "Bad.mo"), "-o", str(tmp_path / "o"), "-q",
                     "--stubs", "--no-build"]) == FAILED
    assert "R4" in capsys.readouterr().err


def test_validate_report_with_stubs(ex, tmp_path, capsys):
    out = tmp_path / "out"
    assert cli.main(["prove", *_args(ex, out, "--stubs", "--no-build")]) == FAILED
    assert cli.main(["validate", *_args(ex, out, "--stubs", "-n", "5")]) == OK
    rec = json.loads((out / "record.json").read_text())
    assert rec["guarantees"][0]["margin"]["hi"] == pytest.approx(0.5)
    assert rec["guarantees"][0]["kept"]["method"] == "stub-tight"
    assert cli.main(["report", *_args(ex, out)]) == OK
    assert (out / "report.pdf").read_bytes()[:4] == b"%PDF"
    plant = ex / PLANT
    plant.write_text(plant.read_text().replace("kd = 0.8", "kd = 0.9"))
    assert cli.main(["report", *_args(ex, out)]) == INFEASIBLE
    assert "stale" in capsys.readouterr().err


def _fake_runs(out: Path):
    """A record and MA-HS-CSV files as `dynacert validate` writes them."""
    from dynacert.validate import mahscsv
    rec = {"guarantees": [{"id": "MSD-1", "name": "e", "target": "e.u", "kind": "Bound",
                           "limit": "1", "kept": {"bound": "9/10", "built": True,
                                                  "method": "lmi", "stub": False}}],
           "assumptions": [{"kind": "PeakBounded", "name": "d", "targets": ["plant.d"],
                            "bound": ["1"]}]}
    (out / "backend" / "runs" / "worst").mkdir(parents=True)
    (out / "backend" / "falsify").mkdir(parents=True)
    (out / "record.json").write_text(json.dumps(rec))
    t = np.linspace(0, 5, 51)
    for k in range(3):
        mahscsv.write(out / "backend" / "runs" / f"sample_{k + 1}.csv",
                      {"time": t, "plant.d": np.sin(t + k), "e.u": 0.3 * np.sin(t + k)})
    for d in ("runs/worst", "falsify"):
        f = mahscsv.write(out / "backend" / d / "MSD-1.csv",
                          {"time": t, "plant.d": np.sign(np.sin(t)), "e.u": 0.8 * np.sin(t)})
        f.with_suffix(".json").write_text(json.dumps({"inputs": ["plant.d"], "worst": 0.8,
                                                      "method": "falsify/adjoint"}))


def test_plot_reads_out_only(tmp_path, capsys):
    out = tmp_path / "out"
    out.mkdir()
    assert cli.main(["plot", str(out)]) == INFEASIBLE               # no record
    _fake_runs(out)
    assert cli.main(["plot", str(out)]) == OK
    for k in ("runs", "worst"):
        assert (out / "plots" / f"{k}.png").read_bytes()[:4] == b"\x89PNG"
    assert cli.main(["plot", str(out), "--what", "worst", "-o", str(tmp_path / "w.png")]) == OK
    assert (tmp_path / "w.png").is_file()
    assert cli.main(["plot", str(out), "-o", str(tmp_path / "f.png")]) == OK
    assert (tmp_path / "f_runs.png").is_file() and (tmp_path / "f_worst.png").is_file()


def test_report_embeds_the_plots(tmp_path, monkeypatch):
    from dynacert.report import pdf
    out = tmp_path / "out"
    out.mkdir()
    _fake_runs(out)
    seen = []
    monkeypatch.setattr(pdf, "latex", lambda rec, figs, stale: seen.extend(figs) or "x")
    monkeypatch.setattr(pdf.shutil, "which", lambda n: None)
    monkeypatch.setattr(pdf, "_fallback", lambda rec, figs, stale, o: o)
    rec = json.loads((out / "record.json").read_text())
    rec["guarantees"][0].update(evidence=None)
    monkeypatch.setattr(pdf, "bounds_figure", lambda *a: None)
    monkeypatch.setattr(pdf, "runs_figure", lambda *a: None)
    pdf.render(rec, out, out / "report.pdf")
    assert [Path(f).name for f, _ in seen] == ["mc_runs.png", "worst_case.png"]


def test_scaled_spec_and_bisection(ex, tmp_path):
    inp = cli.Inputs(ex / SPEC, ex / PLANT, MODEL, tmp_path / "out", tmp_path, [str(ex)])

    def screen(f: Path, model: str):
        s = F(f.parent.name[2:])
        return s <= F(3, 4), "fake"

    res = mx.search(inp, ["d"], steps=4, screen_fn=screen)
    assert res.best == F(3, 4)
    assert [float(s) for s, *_ in res.log][:2] == [1.0, 0.5]
    text = res.spec_file.read_text()
    assert f"extends {MODEL}(d(bound = 0.75))" in text
    assert f"model {MODEL} " in text                              # carried, see maximize.py
    with pytest.raises(mx.BadBlocks, match="not an Assume block"):
        mx.search(inp, ["nope"], screen_fn=screen)
    with pytest.raises(mx.BadBlocks, match="not an Assume block"):
        mx.search(inp, ["x"], screen_fn=screen)                   # a guarantee


def test_maximize_end_to_end(ex, tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(mx, "screen", lambda inp, f, m, **k: (F(f.parent.name[2:]) <= 2, "f"))
    out = tmp_path / "out"
    assert cli.main(["maximize", *_args(ex, out, "--scale", "d", "--stubs", "--no-build",
                                        "--steps", "2")]) == FAILED   # stubs: not built
    spec = (out / "Spec.lean").read_text()
    assert f"{MODEL}Scaled" in spec and "peak := [\n    (0, (2 : ℚ))]" in spec
    assert (out / f"{MODEL}Scaled.mo").is_file()
    assert json.loads((out / "backend" / "maximize" / "levels.json").read_text())
    assert "scale: 2 on d" in capsys.readouterr().out
    assert cli.main(["maximize", *_args(ex, out, "--scale", "x")]) == INFEASIBLE


def test_lake_is_capped(monkeypatch):
    monkeypatch.setattr(project, "have_systemd_user", lambda: True)
    cmd = project.capped(["lake", "build"], "8G")
    assert cmd[:2] == ["flock", str(project.LOCK)]
    assert "MemoryMax=8G" in cmd and "MemorySwapMax=0" in cmd and cmd[-2:] == ["lake", "build"]
    monkeypatch.setattr(project, "have_systemd_user", lambda: False)
    assert "systemd-run" not in project.capped(["lake"], "8G")


@pytest.mark.skipif(not (shutil.which("lake") and (REPO / "lean" / ".lake" / "build").is_dir()),
                    reason="needs the built Lean library")
def test_out_rebuilds_with_plain_lake(ex, tmp_path):
    out = tmp_path / "out"
    assert cli.main(["prove", *_args(ex, out, "--stubs")]) == FAILED   # stubs never prove
    r = subprocess.run([str(REPO / "scripts" / "lean-capped.sh"), "-m", "8G", "lake", "build"],
                       cwd=out, capture_output=True, text=True, timeout=1800)
    assert r.returncode == 0, r.stdout + r.stderr
    assert "post-update" not in r.stdout + r.stderr and "Cloning" not in r.stdout + r.stderr


def test_usage_errors(ex):
    assert cli.main([]) == USAGE
    assert cli.main(["frobnicate", str(ex / SPEC)]) == USAGE
    assert cli.main(["prove"]) == USAGE
    assert cli.main(["prove", str(ex / "missing.mo")]) == USAGE
    assert cli.main(["prove", "a.mo", "b.mo", "c.mo"]) == USAGE
    assert cli.main(["maximize", str(ex / SPEC)]) == USAGE      # no --scale


def test_python_dash_m(ex, tmp_path):
    r = subprocess.run([sys.executable, "-m", "dynacert", "--version"], cwd=PY,
                       capture_output=True, text=True, timeout=60)
    assert r.returncode == 0 and r.stdout.startswith("dynacert 2.")
    r = subprocess.run([sys.executable, "-m", "dynacert", "report",
                        str(ex / SPEC), "-o", str(tmp_path / "o")], cwd=PY,
                       capture_output=True, text=True, timeout=120)
    assert r.returncode == INFEASIBLE and "no record" in r.stderr
