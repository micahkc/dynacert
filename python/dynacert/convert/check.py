"""Compile a converted spec through rumoca (and optionally OpenModelica).

rumoca: `rumoca compile <Guarantees>.mo --model <Guarantees> --source-root <each sibling .mo>
--source-root modelica/ --emit dae-json`. The siblings are passed as files, not as the
directory: rumoca 0.10.3 fails to resolve members of library blocks (`d.y`) when the main file
also lies inside a `--source-root` directory (repro in docs/conversion.md).

omc: `loadFile` of the library, plant and envelope, then `checkModel` of the guarantees model.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from .dc1 import MODELICA_MODELS, needs_libraries

REPO = Path(__file__).resolve().parents[3]
LIBRARY = REPO / "modelica"


def rumoca_binary() -> str:
    b = os.environ.get("DYNACERT2_RUMOCA") or str(Path.home() / ".cargo/bin/rumoca")
    if not Path(b).exists():
        b = shutil.which("rumoca") or b
    return b


def _libs(d: Path) -> list[Path]:
    text = "".join(p.read_text() for p in d.glob("*.mo"))
    return [MODELICA_MODELS] if needs_libraries(text) else []


def _first_error(text: str) -> str:
    lines = [ln.strip() for ln in text.splitlines()
             if ln.strip() and "WD001" not in ln and not ln.strip()[:1] in "│╭╰·"]
    import re
    clean = [re.sub(r"\x1b\[[0-9;]*m", "", ln) for ln in lines]
    errs = [ln for ln in clean if "[E" in ln or "error" in ln.lower()]
    return (errs or clean or ["(no output)"])[0][:300]


def rumoca_check(d: Path, model: str, timeout: int = 900) -> tuple[bool, str]:
    d = Path(d)
    main = d / f"{model}.mo"
    cmd = [rumoca_binary(), "compile", str(main), "--model", model]
    for p in sorted(d.glob("*.mo")):
        if p != main:
            cmd += ["--source-root", str(p)]
    cmd += ["--source-root", str(LIBRARY)]
    with tempfile.TemporaryDirectory() as tmp:
        cmd += ["--emit", "dae-json", "--output", str(Path(tmp) / "dae.json")]
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout,
                               env={**os.environ, "MODELICAPATH": ":".join(map(str, _libs(d)))})
        except subprocess.TimeoutExpired:
            return False, f"timeout after {timeout} s"
        ok = r.returncode == 0 and (Path(tmp) / "dae.json").exists()
    return ok, "ok" if ok else _first_error(r.stderr + r.stdout)


def omc_check(d: Path, model: str, plant_file: str, envelope: str,
              timeout: int = 600) -> tuple[bool, str]:
    omc = shutil.which("omc")
    if not omc:
        return False, "omc not found"
    d = Path(d).resolve()
    files = [LIBRARY / "DynaCert" / "package.mo"]
    files += [lib / "LieGroups" / "package.mo" for lib in _libs(d)]
    files += [d / plant_file, d / f"{envelope}.mo", d / f"{model}.mo"]
    lines = [f'loadFile("{f}"); getErrorString();' for f in files]
    lines.append(f"checkModel({model}); getErrorString();")
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / "check.mos"
        script.write_text("\n".join(lines) + "\n")
        try:
            r = subprocess.run([omc, str(script)], capture_output=True, text=True,
                               timeout=timeout, cwd=tmp)
        except subprocess.TimeoutExpired:
            return False, f"timeout after {timeout} s"
    out = r.stdout
    ok = "Check of " in out and "completed successfully" in out
    if ok:
        return True, "ok"
    errs = [ln for ln in out.splitlines() if "Error" in ln]
    return False, (errs[0] if errs else out.strip().splitlines()[-1] if out.strip() else "no output")[:300]
