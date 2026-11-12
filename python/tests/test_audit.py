"""Tests for scripts/audit_cert.py (D8): DynaCert 1 certificates pass, planted escapes fail."""
from __future__ import annotations

import importlib.util
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
SCRIPT = REPO / "scripts" / "audit_cert.py"
DC1_CERTS = Path(os.environ.get("DYNACERT1_CERTS",
                                REPO.parent / "dynacert" / "certs" / "Certs"))

_spec = importlib.util.spec_from_file_location("audit_cert", SCRIPT)
audit = importlib.util.module_from_spec(_spec)
sys.modules["audit_cert"] = audit
_spec.loader.exec_module(audit)

FIXTURE_CERT = """\
import Certs.Toy.Spec
import Dynacert.Linear.Channels

/-! GENERATED; the kernel checks everything (`decide +kernel`, no `native_decide`, no sorry). -/

set_option linter.style.longLine false
set_option maxRecDepth 10000

namespace Toy.Cert

open Matrix Dynacert Dynacert.Linear Toy

def P : Matrix (Fin 1) (Fin 1) ℚ := !![2]
def model : LTIModel 1 1 where
  A := !![-1]
  B := !![0]
def level : ℚ := 3/2

theorem f_apply (z : Fin 1 → ℝ) : model.toSystem.f z ![0] = ![-(z 0)] := by
  funext i
  fin_cases i <;> simp only [LTIModel.toSystem, model, toReal, mulVec, dotProduct] <;> ring

theorem budget_le : ((1 : ℚ) : ℝ) ≤ (level : ℝ) := by
  have h : (1 : ℚ) ≤ level := by decide +kernel
  exact_mod_cast h

theorem certified : Spec.Claim ![1] := by
  intro p u x hp h
  obtain ⟨e0, e1⟩ := h
  refine ⟨?_, ?_⟩
  · linear_combination (1 : ℝ) * e0
  · exact budget_le.trans (by norm_num)

end Toy.Cert
"""

FIXTURE_SPEC = """\
import Certs.Toy.Model
namespace Toy.Spec
def Claim (b : Fin 1 → ℚ) : Prop := True
end Toy.Spec
"""

FIXTURE_MODEL = """\
import Rumoca.Prelude
namespace Toy
structure States where
  x : ℝ
end Toy
"""


def _write_toy(tmp: Path, cert: str = FIXTURE_CERT, spec: str = FIXTURE_SPEC,
               model: str = FIXTURE_MODEL) -> Path:
    d = tmp / "Certs" / "Toy"
    d.mkdir(parents=True, exist_ok=True)
    (d / "Cert.lean").write_text(cert)
    (d / "Spec.lean").write_text(spec)
    (d / "Model.lean").write_text(model)
    return d


def _errors(path: Path) -> list[str]:
    return [f.rule + ": " + f.message for f in audit.audit_file(path).errors]


def test_fixture_passes(tmp_path):
    d = _write_toy(tmp_path)
    for f in d.glob("*.lean"):
        assert _errors(f) == [], f


def test_comments_and_strings_are_ignored(tmp_path):
    cert = FIXTURE_CERT.replace("def P", '/-- uses sorry? no: "native_decide" -/\ndef P')
    d = _write_toy(tmp_path, cert=cert)
    assert _errors(d / "Cert.lean") == []


PLANTS = {
    "native_decide": ("by decide +kernel", "by native_decide"),
    "sorry": ("exact_mod_cast h", "sorry"),
    "admit": ("exact_mod_cast h", "admit"),
    "axiom": ("end Toy.Cert", "axiom foo : False\nend Toy.Cert"),
    "aesop": ("· linear_combination (1 : ℝ) * e0", "· aesop"),
    "decide-native": ("by decide +kernel", "by decide +native"),
    "bare-decide": ("by decide +kernel", "by decide"),
    "skip-kernel": ("set_option maxRecDepth 10000", "set_option debug.skipKernelTC true"),
    "unregistered-simp": ("simp only [LTIModel.toSystem,", "simp only [mul_self_nonneg,"),
    "eval": ("end Toy.Cert", "#eval 1\nend Toy.Cert"),
    "macro": ("end Toy.Cert", 'macro "foo" : tactic => `(tactic| rfl)\nend Toy.Cert'),
    "implemented_by": ("def level", "@[implemented_by P] def level"),
    "exact?": ("exact_mod_cast h", "exact?"),
    "omega-search-polyrith": ("exact_mod_cast h", "polyrith"),
    "shape-weak-claim": ("theorem certified : Spec.Claim ![1]", "theorem certified : True"),
    "shape-spec-redefined": ("def level", "def Spec.Claim (b : Fin 1 → ℚ) : Prop := True\ndef level"),
    "import": ("import Dynacert.Linear.Channels", "import Lean.Elab.Tactic"),
    "nested-tactic": ("(by norm_num)", "(by nlinarith [sq_nonneg 1]; tauto)"),
    "ofReduceBool": ("exact_mod_cast h", "exact Lean.ofReduceBool _ _ rfl"),
}


@pytest.mark.parametrize("name", sorted(PLANTS))
def test_planted_construct_is_flagged(tmp_path, name):
    old, new = PLANTS[name]
    assert old in FIXTURE_CERT, name
    d = _write_toy(tmp_path, cert=FIXTURE_CERT.replace(old, new, 1))
    assert _errors(d / "Cert.lean"), f"{name} was not flagged"


@pytest.mark.parametrize("fname", ["Spec.lean", "Model.lean"])
def test_forbidden_tokens_in_model_and_spec(tmp_path, fname):
    d = _write_toy(tmp_path)
    f = d / fname
    f.write_text(f.read_text() + "theorem bad : False := by sorry\naxiom ax : False\n")
    rules = _errors(f)
    assert any("sorry" in r for r in rules) and any("axiom" in r for r in rules)


def test_legacy_tactic_warns_and_strict_fails(tmp_path):
    d = _write_toy(tmp_path, cert=FIXTURE_CERT.replace("(by norm_num)", "(by linarith)"))
    rep = audit.audit_file(d / "Cert.lean")
    assert not rep.errors
    assert any(f.rule == "legacy-tactic" for f in rep.findings)
    assert audit.main([str(d / "Cert.lean"), "-q"]) == 0
    assert audit.main([str(d / "Cert.lean"), "-q", "--strict"]) == 1


def test_cli_exit_codes(tmp_path):
    d = _write_toy(tmp_path)
    ok = subprocess.run([sys.executable, str(SCRIPT), "-q", str(d)], capture_output=True)
    assert ok.returncode == 0, ok.stdout
    (d / "Cert.lean").write_text(FIXTURE_CERT.replace("exact_mod_cast h", "sorry"))
    bad = subprocess.run([sys.executable, str(SCRIPT), "-q", str(d)], capture_output=True,
                         text=True)
    assert bad.returncode == 1 and "sorry" in bad.stdout
    missing = subprocess.run([sys.executable, str(SCRIPT), str(tmp_path / "nope")],
                             capture_output=True)
    assert missing.returncode == 2


needs_dc1 = pytest.mark.skipif(not DC1_CERTS.is_dir(),
                               reason=f"DynaCert 1 certificates not found at {DC1_CERTS}")


@needs_dc1
def test_every_dynacert1_certificate_passes():
    files = audit.iter_lean([str(DC1_CERTS)])
    assert len(files) > 300
    failures = [str(f) for r in map(audit.audit_file, files) for f in r.errors]
    assert failures == []


@needs_dc1
@pytest.mark.parametrize("plant", ["native_decide", "sorry", "axiom", "aesop"])
def test_planted_in_real_dynacert1_certificate(tmp_path, plant):
    src = DC1_CERTS / "ClosedLoop"
    dst = tmp_path / "Certs" / "ClosedLoop"
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns("*.png", "*.json", "*.py", "*.mo"))
    cert = dst / "Cert.lean"
    text = cert.read_text()
    assert audit.audit_file(cert).errors == []
    if plant == "native_decide":
        text = text.replace("by decide +kernel", "by native_decide", 1)
    elif plant == "sorry":
        text = text.replace("exact_mod_cast h", "sorry", 1)
    elif plant == "axiom":
        text = text.replace("namespace ClosedLoop.Cert", "axiom foo : False\n\nnamespace ClosedLoop.Cert")
    else:
        text = text.replace("linear_combination (1 : ℝ) * e4", "aesop", 1)
    assert text != cert.read_text()
    cert.write_text(text)
    assert audit.audit_file(cert).errors, plant
