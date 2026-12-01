"""D5: certificate record, schema, hashing, staleness, the check engine."""

from __future__ import annotations

import json
import shutil
from fractions import Fraction
from pathlib import Path

import pytest

import sys
PY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PY))                                       # this checkout's dynacert
for _m in [m for m in sys.modules if m == "dynacert" or m.startswith("dynacert.")]:
    if str(PY) not in (getattr(sys.modules[_m], "__file__", "") or ""):
        del sys.modules[_m]

from dynacert import record  # noqa: E402
from dynacert.methods.contract import YES, Candidate  # noqa: E402
from dynacert.record import check, core, hashing, stubs, versions  # noqa: E402
from dynacert.spec import sets  # noqa: E402

FIX = Path(__file__).parent / "fixtures" / "ClosedLoop"


@pytest.fixture
def tree(tmp_path):
    """A throwaway project with the ClosedLoop fixture."""
    (tmp_path / "pyproject.toml").write_text('[project]\nversion = "2.0.0.test"\n')
    (tmp_path / "lean").mkdir()
    d = tmp_path / "examples" / "ClosedLoop"
    shutil.copytree(FIX, d)
    return tmp_path, d / "ClosedLoopTracking.mo"


def _spec(path):
    return stubs.read_spec(path)


def _record(root, path, runs=None):
    s = _spec(path)
    runs = check.run(None, s, stubs.methods()) if runs is None else runs
    return core.new(s, runs, root=root)


def test_schema_is_valid_json_schema():
    jsonschema = pytest.importorskip("jsonschema")
    jsonschema.Draft202012Validator.check_schema(core.schema())


def test_stub_record_matches_schema_and_is_honest(tree):
    root, path = tree
    rec = _record(root, path)
    assert core.check_schema(rec) == []
    assert core._validate(rec, core.schema(), core.schema(), "$") == []
    g = rec["guarantees"][0]
    assert g["id"] == "REQ-12" and g["verdict"] == "undecided"
    assert g["kept"] == {"method": "stub-tight", "bound": "4/5", "built": False, "stub": True}
    assert g["margin"] == {"lo": None, "hi": None}          # unbuilt bound never counts
    assert g["unchecked_margin_lo"] == pytest.approx(0.2)
    assert rec["theorem"]["built"] is False and "stub" in rec["theorem"]["note"]
    st = {m["name"]: m["status"] for m in rec["methods"]}
    assert st == {"stub-loose": "not built", "stub-tight": "not built",
                  "stub-refuses": "refused"}
    assert all(m["stub"] for m in rec["methods"])
    assert rec["spec"]["source"] == "examples/ClosedLoop/ClosedLoopTracking.mo"
    assert rec["hashes"]["plant"]["files"] == ["examples/ClosedLoop/ClosedLoop.mo"]
    assert rec["hashes"]["spec"]["classes"] == ["ClosedLoopEnvelope", "ClosedLoopTracking"]
    assert set(rec["times"]) == {"stub-loose", "stub-tight", "stub-refuses"}


def test_write_load_roundtrip(tree, tmp_path):
    root, path = tree
    rec = _record(root, path)
    p = record.write(rec, record.path_for(tmp_path / "out"))
    assert record.load(p) == json.loads(json.dumps(rec))


def test_write_rejects_invalid(tree, tmp_path):
    root, path = tree
    rec = _record(root, path)
    rec["guarantees"][0]["limit"] = "one"
    with pytest.raises(ValueError, match="schema"):
        record.write(rec, tmp_path / "r.json")


def test_hand_validator_catches_errors(tree):
    root, path = tree
    rec = _record(root, path)
    sch = core.schema()
    bad = json.loads(json.dumps(rec))
    del bad["hashes"]
    bad["guarantees"][0]["verdict"] = "maybe"
    bad["guarantees"][0]["kept"]["bound"] = "0.8"
    errs = core._validate(bad, sch, sch, "$")
    assert any("missing hashes" in e for e in errs)
    assert any("maybe" in e for e in errs)
    assert any("oneOf" in e for e in errs)                    # kept: bad rational


class _Built:
    """A fake method whose result 'builds'."""
    name, cost, stub = "fake", 5, False

    def __init__(self, bound):
        self.bound = bound

    def applies(self, model, spec):
        return YES

    def search(self, model, spec):
        return Candidate(self.name, {g.id: self.bound for g in spec.guarantees})

    def emit(self, cand, model, spec):
        return "-- lean"


def _builder(text, method, spec):
    return check.BuildResult(True, theorem=f"{spec.model}.Cert.certified", file="Cert.lean",
                             kernel_seconds=1.5)


def test_built_bound_proves_and_tightest_built_is_kept(tree):
    root, path = tree
    s = _spec(path)
    ms = [*stubs.methods(), _Built(Fraction(9, 10))]
    runs = check.run(None, s, ms, builder=_builder)
    rec = core.new(s, runs, root=root)
    g = rec["guarantees"][0]
    # stub-tight (0.8) is tighter but not built: the built 0.9 is kept
    assert g["kept"]["method"] == "fake" and g["kept"]["built"]
    assert g["verdict"] == "proved" and g["margin"]["lo"] == pytest.approx(0.1)
    assert g["built"] == ["fake"]
    assert rec["theorem"] == {"name": "ClosedLoopTracking.Cert.certified",
                              "file": "Cert.lean", "built": True, "check": "kernel"}
    assert rec["times"]["fake"]["kernel_seconds"] == 1.5


def test_policy_first_skips_after_proof(tree):
    _, path = tree
    s = _spec(path)
    runs = check.run(None, s, [_Built(Fraction(1, 2)), *stubs.methods()], builder=_builder,
                     policy="first")
    assert [r.status for r in runs] == ["built", "skipped", "skipped", "skipped"]
    with pytest.raises(ValueError):
        check.run(None, s, [], policy="best")


def test_method_errors_are_recorded_not_raised(tree):
    _, path = tree

    class Boom(_Built):
        name = "boom"

        def search(self, model, spec):
            raise RuntimeError("solver crashed")

    runs = check.run(None, _spec(path), [Boom(1)])
    assert runs[0].status == "error" and "solver crashed" in runs[0].reason


def test_evidence_sets_upper_end_and_violation(tree):
    root, path = tree
    rec = _record(root, path)
    s = _spec(path)
    rec = record.apply_evidence(rec, stubs.validate(s, n=7), n=7, seed=3, stub=True)
    g = rec["guarantees"][0]
    assert g["margin"]["hi"] == pytest.approx(0.5) and g["verdict"] == "undecided"
    assert g["evidence"]["stub"] and rec["validation"] == {"ran": True, "n": 7, "seed": 3,
                                                           "stub": True}
    rec = record.apply_evidence(rec, stubs.validate(s, n=7, factor=1.5), n=7, seed=3)
    assert rec["guarantees"][0]["verdict"] == "violated"
    assert core.check_schema(rec) == []


def test_lower_guarantee_tightness():
    s = sets.Spec("M", "m.mo", "p", "P", [], [sets.Lower("y", "p.y", 1, "R1")])
    runs = check.run(None, s, [stubs.StubMethod("a", 0, Fraction(1, 2)),
                               stubs.StubMethod("b", 1, Fraction(9, 10))])
    assert runs[0].candidate.bounds["R1"] == Fraction(3, 2)
    assert core.tighter("Lower", Fraction(3, 2), Fraction(11, 10))
    assert not core.tighter("Bound", Fraction(3, 2), Fraction(11, 10))


def test_staleness_follows_plant_and_spec_text(tree):
    root, path = tree
    rec = _record(root, path)
    assert record.stale(rec, root) == []
    d = path.parent
    env = d / "ClosedLoopEnvelope.mo"
    env.write_text(env.read_text().replace("max = 0.3", "max = 0.35"))
    assert [w.split()[0] for w in record.stale(rec, root)] == ["spec"]
    rec = _record(root, path)
    plant = d / "ClosedLoop.mo"
    plant.write_text(plant.read_text() + "\nmodel Unrelated\n  Real z;\nend Unrelated;\n")
    assert record.stale(rec, root) == []                      # other classes don't count
    plant.write_text(plant.read_text().replace("kp = 2.0", "kp = 2.5"))
    assert [w.split()[0] for w in record.stale(rec, root)] == ["plant"]
    path.unlink()
    assert "missing" in record.stale(rec, root)[0]


def test_hashing_closure_and_externals(tmp_path):
    (tmp_path / "P.mo").write_text(
        "model P\n  Sub s;\n  Modelica.Blocks.Continuous.PI pi;\n  parameter Real k = 1;\n"
        "end P;\nblock Sub \"a // tricky string\"\n  extends Base;\nend Sub;\n"
        "partial block Base\n  // model Fake\n  Real y;\nend Base;\n")
    (tmp_path / "S.mo").write_text("model S\n  P plant(k = 2);\n"
                                   "  DynaCert.Guarantee.Bound e(limit = 1, id = \"R\");\n"
                                   "end S;\n")
    h = hashing.source_hashes(tmp_path / "S.mo", "S", "P", tmp_path)
    assert h["plant"]["classes"] == ["Base", "P", "Sub"]
    assert h["plant"]["external"] == ["Modelica.Blocks.Continuous.PI"]
    assert h["spec"]["classes"] == ["S"] and h["spec"]["library"] == ["DynaCert.Guarantee.Bound"]
    assert hashing.last_model(tmp_path / "S.mo") == "S"
    missing = hashing.source_hashes(tmp_path / "S.mo", "S", "Nope", tmp_path)
    assert missing["plant"]["sha256"] is None and "not found" in missing["plant"]["error"]


def test_version_pins(tmp_path):
    (tmp_path / "pyproject.toml").write_text('[project]\nversion = "9.9"\n')
    (tmp_path / "lean").mkdir()
    (tmp_path / "lean" / "lean-toolchain").write_text("leanprover/lean4:v4.29.1\n")
    (tmp_path / "lean" / "lake-manifest.json").write_text(json.dumps({"packages": [
        {"name": "mathlib", "rev": "abc"}, {"name": "gnc", "rev": "def"}]}))
    (tmp_path / "modelica" / "DynaCert").mkdir(parents=True)
    (tmp_path / "modelica" / "DynaCert" / "package.mo").write_text(
        'package DynaCert\n  annotation(version = "0.3.0");\nend DynaCert;\n')
    v = versions.collect(tmp_path)
    assert v["dynacert"].startswith("9.9") and v["library"] == "0.3.0"
    assert (v["lean"], v["mathlib"], v["gnc_lean"]) == ("leanprover/lean4:v4.29.1", "abc",
                                                        "def")
    assert versions.collect(tmp_path, "1.0")["library"] == "1.0"
    assert versions.repo_root(tmp_path / "lean") == tmp_path


def test_stub_reader_reads_the_fixture():
    s = _spec(FIX / "ClosedLoopTracking.mo")
    assert (s.model, s.plant, s.plant_class) == ("ClosedLoopTracking", "plant", "ClosedLoop")
    kinds = [type(a).__name__ for a in s.assumptions]
    assert kinds == ["Interval", "Box", "PeakBounded", "Reference"]
    assert s.assumptions[0].target == "plant.c"
    assert s.assumptions[1].targets == ("plant.x", "plant.v")
    assert s.assumptions[2].targets == ("plant.d",)
    assert s.guarantees[0].limit == 1 and s.guarantees[0].id == "REQ-12"
