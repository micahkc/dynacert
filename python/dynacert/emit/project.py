"""Writing and checking generated certificates (test/dev helpers; untrusted).

`spec_lean(P)` is the Spec.lean the emitters import (a stand-in for the claim generator's).
`single_file(spec, cert)` joins both into one file for `lake env lean` checks without a lake
project. `check(path)` runs it through scripts/lean-capped.sh (global lock, memory cap).
"""

from __future__ import annotations

import subprocess
import time
from pathlib import Path

from ..claim.problem import Problem

REPO = Path(__file__).resolve().parents[3]
LEAN = REPO / "lean"


def spec_lean(P: Problem, name: str = "problem") -> str:
    return ("import Dynacert.Sem.Spec\n\n"
            "set_option linter.style.longLine false\n\n"
            + P.to_lean(name, by_reference=False) + "\n")


def single_file(spec: str, cert: str) -> str:
    """Spec, the certificate's modules (if any) and Cert.lean as one file."""
    mods = getattr(cert, "modules", {}) or {}
    local = {"Spec", *mods}
    imports, body = [], []
    for text in (spec, *mods.values(), cert):
        for line in text.splitlines():
            if line.startswith("import "):
                if line.split()[1] not in local and line not in imports:
                    imports.append(line)
            else:
                body.append(line)
    return "\n".join(imports) + "\n\n" + "\n".join(body) + "\n"


def write(out: Path, cert: str) -> list[str]:
    """Write Cert.lean and its modules into `out`; returns the module names (build order)."""
    out = Path(out)
    for f in out.glob("Cert*.lean"):
        f.unlink()
    mods = getattr(cert, "modules", {}) or {}
    for name, text in mods.items():
        (out / f"{name}.lean").write_text(text)
    (out / "Cert.lean").write_text(str(cert))
    return [*mods, "Cert"]


def check(path: Path, mem: str = "8G", timeout: int = 3600) -> tuple[int, str, float]:
    t = time.time()
    r = subprocess.run([str(REPO / "scripts/lean-capped.sh"), "-m", mem, "lake", "env", "lean",
                        str(path)], cwd=LEAN, capture_output=True, text=True, timeout=timeout)
    return r.returncode, r.stdout + r.stderr, time.time() - t
