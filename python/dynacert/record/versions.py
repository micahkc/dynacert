"""The record's `versions` field: DynaCert, its Modelica library, rumoca, Lean, Mathlib, gnc_lean.

Each value is a string, or None when it cannot be determined on this machine (never a guess).
Lean, Mathlib and gnc_lean come from the Lean project pins (`lean/lean-toolchain`,
`lean/lake-manifest.json`), not from whatever happens to be installed.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
from pathlib import Path


def repo_root(start=None, fallback=None) -> Path:
    """The DynaCert 2 checkout: the first ancestor holding pyproject.toml and lean/; else
    `fallback`, else the checkout this code runs from."""
    here = Path(start or __file__).resolve()
    for d in [here, *here.parents]:
        if (d / "pyproject.toml").is_file() and (d / "lean").is_dir():
            return d
    return Path(fallback).resolve() if fallback else Path(__file__).resolve().parents[3]


def _run(cmd, cwd=None) -> str | None:
    try:
        r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=10)
    except (OSError, subprocess.SubprocessError):
        return None
    return r.stdout.strip() if r.returncode == 0 else None


def dynacert(root: Path) -> str:
    v = "unknown"
    m = re.search(r'^version\s*=\s*"([^"]+)"', (root / "pyproject.toml").read_text()
                  if (root / "pyproject.toml").is_file() else "", re.M)
    if m:
        v = m.group(1)
    sha = _run(["git", "rev-parse", "--short=12", "HEAD"], cwd=root)
    if sha:
        dirty = _run(["git", "status", "--porcelain", "--untracked-files=no"], cwd=root)
        v += f"+g{sha}" + (".dirty" if dirty else "")
    return v


def library(root: Path, spec_version: str = "") -> str | None:
    """The spec's declared library version, else the checked-in library's `version`."""
    if spec_version:
        return spec_version
    pkg = root / "modelica" / "DynaCert" / "package.mo"
    if pkg.is_file():
        m = re.search(r'\bversion\s*=\s*"([^"]+)"', pkg.read_text(errors="replace"))
        if m:
            return m.group(1)
    return None


def rumoca() -> str | None:
    exe = os.environ.get("DYNACERT_RUMOCA") or shutil.which("rumoca") or \
        str(Path.home() / ".cargo" / "bin" / "rumoca")
    if not Path(exe).is_file():
        return None
    return _run([exe, "--version"])


def lean_pins(root: Path) -> dict:
    out = {"lean": None, "mathlib": None, "gnc_lean": None}
    tc = root / "lean" / "lean-toolchain"
    if tc.is_file():
        out["lean"] = tc.read_text().strip() or None
    man = root / "lean" / "lake-manifest.json"
    if man.is_file():
        try:
            pkgs = json.loads(man.read_text()).get("packages", [])
        except ValueError:
            pkgs = []
        for p in pkgs:
            name = str(p.get("name", "")).lower()
            rev = p.get("rev") or p.get("inputRev")
            if name == "mathlib":
                out["mathlib"] = rev
            elif name in ("gnc_lean", "gnclean", "gnc"):
                out["gnc_lean"] = rev
    return out


def collect(root: Path | None = None, spec_library_version: str = "") -> dict:
    root = root or repo_root()
    return {"dynacert": dynacert(root), "library": library(root, spec_library_version),
            "rumoca": rumoca(), **lean_pins(root)}
