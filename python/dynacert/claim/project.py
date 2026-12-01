"""The output directory `OUT` as a standalone Lean project, and capped Lean builds.

    OUT/
      lakefile.toml        requires the dynacert Lean library (a path, or git URL + rev)
      lake-manifest.json   pinned (path mode: so `lake build` never runs `lake update`)
      lean-toolchain       the library's toolchain
      Spec.lean            the claim (plant + spec only)
      Model.lean           rumoca's lean-dae export of the plant (when available)
      Cert.lean            the certificate (from an emitter), ends in `theorem certified`
      record.json, report.pdf
      backend/             rumoca exports, solver inputs/outputs, Monte Carlo runs

`cd OUT && lake build` re-checks everything without the Python package.

Path mode (default) points `packagesDir` at the library's own `.lake/packages`, so Mathlib is
neither cloned nor rebuilt; the library's build is replayed. Git mode requires
`dynacert` from a URL and rev (subdirectory `lean`); run `lake exe cache get` there first.

Every `lake`/`lean` call goes through `lake()`, the same caps as `scripts/lean-capped.sh`:
the machine-wide lock (`flock`), `systemd-run --user --scope -p MemoryMax=… -p
MemorySwapMax=0`, `nice -n 10`, `LEAN_NUM_THREADS=3`; without a systemd user session only the
lock, nice and thread cap apply (the container's memory limit is the cap).
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
LEAN = Path(os.environ.get("DYNACERT_LEAN", REPO / "lean"))
LOCK = Path(os.environ.get("DYNACERT_LEAN_LOCK", Path.home() / ".cache" / "dynacert-lean.lock"))


# ---- capped processes ------------------------------------------------------------------------

def have_systemd_user() -> bool:
    if not shutil.which("systemd-run") or not shutil.which("systemctl"):
        return False
    r = subprocess.run(["systemctl", "--user", "show-environment"], capture_output=True)
    return r.returncode == 0


_UNITS = [0]


def scope_unit() -> str:
    """A fresh transient scope name, so the scope's fate can be asked after it exits."""
    _UNITS[0] += 1
    return f"dynacert-lean-{os.getpid()}-{_UNITS[0]}"


def capped(cmd: list[str], memory: str = "8G", lock: bool = True,
           unit: str | None = None) -> list[str]:
    """`cmd` under the Lean lock (optional), a memory cap and low priority. `unit` names the
    systemd scope (see `cap_killed`)."""
    pre = []
    if lock and shutil.which("flock"):
        LOCK.parent.mkdir(parents=True, exist_ok=True)
        pre = ["flock", str(LOCK)]
    if have_systemd_user():
        pre += ["systemd-run", "--user", "--scope", "--quiet", f"-p", f"MemoryMax={memory}",
                "-p", "MemorySwapMax=0"] + ([f"--unit={unit}"] if unit else [])
    return pre + ["nice", "-n", "10", *cmd]


def cap_killed(unit: str | None, code: int, out: str) -> bool:
    """Did the memory cap kill the run? A scope whose processes the kernel OOM-killed stays
    behind as a failed unit with `Result=oom-kill` (asked, then reset); otherwise fall back on
    the exit status (SIGKILL) and the output."""
    if unit and have_systemd_user():
        r = subprocess.run(["systemctl", "--user", "show", "-p", "Result", "--value",
                            f"{unit}.scope"], capture_output=True, text=True)
        res = (r.stdout or "").strip()
        subprocess.run(["systemctl", "--user", "reset-failed", f"{unit}.scope"],
                       capture_output=True)
        if res == "oom-kill":
            return True
    low = out.lower()
    return code in (137, -9) or "oom-kill" in low or "exited with code 137" in low or (
        "memory" in low and "killed" in low)


@dataclass
class Run:
    ok: bool
    code: int
    out: str
    seconds: float
    killed_for_memory: bool = False


def lake(args: list[str], cwd: Path, memory: str = "8G", timeout: float | None = None) -> Run:
    """A capped `lake …` in `cwd`. A run killed by the cap is reported, never retried."""
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "3"))
    t0 = time.perf_counter()
    unit = scope_unit()
    try:
        r = subprocess.run(capped(["lake", *args], memory, unit=unit), cwd=cwd, env=env,
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired as e:
        return Run(False, -1, f"timeout after {timeout}s\n{e.stdout or ''}",
                   time.perf_counter() - t0)
    out = (r.stdout or "") + (r.stderr or "")
    oom = r.returncode != 0 and cap_killed(unit, r.returncode, out)
    return Run(r.returncode == 0, r.returncode, out, time.perf_counter() - t0, oom)


# ---- the project -----------------------------------------------------------------------------

@dataclass
class Library:
    """Where OUT gets the dynacert Lean library from."""
    path: Path | None = LEAN
    git: str | None = None
    rev: str | None = None

    def require(self) -> str:
        if self.git:
            return (f'[[require]]\nname = "dynacert"\ngit = "{self.git}"\n'
                    f'rev = "{self.rev or "main"}"\nsubDir = "lean"\n')
        return f'[[require]]\nname = "dynacert"\npath = "{Path(self.path).resolve()}"\n'


def cert_modules(out: Path) -> list[str]:
    """Modules of a multi-file certificate (`CertCommon`, `CertM0`, …), in build order: the
    emitter writes them next to Cert.lean, which imports them."""
    names = [f.stem for f in Path(out).glob("Cert?*.lean")]

    def key(n):
        tail = n[len("Cert"):]
        if tail.startswith("M") and tail[1:].isdigit():
            return (1, int(tail[1:]), n)
        return (0, 0, n)
    return sorted(names, key=key)


def libs(out: Path) -> list[str]:
    out = Path(out)
    head = [m for m in ("Spec", "Model") if (out / f"{m}.lean").is_file()]
    if not (out / "Cert.lean").is_file():
        return head
    return head + cert_modules(out) + ["Cert"]


def write_cert(out: Path, text: str) -> list[str]:
    """OUT/Cert.lean and its modules (`text.modules`, from `dynacert.emit`); stale modules
    of an earlier certificate are removed. Returns the certificate's lean_libs, build order."""
    out = Path(out)
    for f in out.glob("Cert?*.lean"):
        f.unlink()
    mods = getattr(text, "modules", None) or {}
    for name, body in mods.items():
        (out / f"{name}.lean").write_text(body)
    (out / "Cert.lean").write_text(str(text))
    return [*mods, "Cert"]


def save_cert(certs: Path, method: str, text: str) -> Path:
    """backend/certs/<method>.lean plus backend/certs/<method>/<Module>.lean."""
    certs = Path(certs)
    certs.mkdir(parents=True, exist_ok=True)
    saved = certs / f"{method}.lean"
    saved.write_text(str(text))
    d = certs / method
    if d.is_dir():
        shutil.rmtree(d)
    mods = getattr(text, "modules", None) or {}
    if mods:
        d.mkdir()
        for name, body in mods.items():
            (d / f"{name}.lean").write_text(body)
    return saved


def restore_cert(out: Path, certs: Path, method: str) -> bool:
    """Copy a saved certificate (and its modules) back to OUT; False if absent."""
    out, certs = Path(out), Path(certs)
    f = certs / f"{method}.lean"
    if not f.is_file():
        return False
    for g in out.glob("Cert?*.lean"):
        g.unlink()
    d = certs / method
    if d.is_dir():
        for g in d.glob("*.lean"):
            shutil.copy(g, out / g.name)
    shutil.copy(f, out / "Cert.lean")
    return True


def lakefile(out: Path, lib: Library) -> str:
    targets = libs(out)
    L = ['name = "cert"',
         "defaultTargets = [" + ", ".join(f'"{t}"' for t in targets) + "]"]
    if not lib.git:
        L.append(f'packagesDir = "{(Path(lib.path) / ".lake" / "packages").resolve()}"')
    L += ["", "# Generated by DynaCert: `lake build` re-checks Spec, Model and Cert.", "",
          lib.require()]
    for t in targets:
        L += [f"[[lean_lib]]\nname = \"{t}\"\n"]
    return "\n".join(L)


def manifest(lib: Library) -> dict | None:
    """The pinned manifest in path mode: the library as a path package plus its own
    packages, inherited (what `lake update` writes, without running its hooks)."""
    if lib.git:
        return None
    src = Path(lib.path) / "lake-manifest.json"
    m = json.loads(src.read_text())
    pk = [{"type": "path", "scope": "", "name": "dynacert",
           "manifestFile": "lake-manifest.json", "inherited": False,
           "dir": str(Path(lib.path).resolve()), "configFile": "lakefile.toml"}]
    for p in m.get("packages", []):
        pk.append(dict(p, inherited=True))
    return {"version": m.get("version", "1.1.0"),
            "packagesDir": str((Path(lib.path) / ".lake" / "packages").resolve()),
            "packages": pk, "name": "cert", "lakeDir": ".lake"}


class LibraryMissing(RuntimeError):
    """OUT cannot be checked without rebuilding Mathlib: refuse instead."""


def check_library(lib: Library) -> None:
    """Path mode needs the dynacert Lean library *with its build*: `lean/.lake/packages` with
    Mathlib's compiled oleans, so `lake build` in OUT replays instead of cloning or rebuilding
    Mathlib. Raise `LibraryMissing` with what to do otherwise."""
    if lib.git:
        return
    root = Path(lib.path)
    need = {
        "the library": root / "lakefile.toml",
        "its manifest": root / "lake-manifest.json",
        "its packages (Mathlib, gnc_lean)": root / ".lake" / "packages" / "mathlib",
        "Mathlib's build": root / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib",
        "the library's build": root / ".lake" / "build" / "lib",
    }
    missing = [f"{what} ({p})" for what, p in need.items() if not p.exists()]
    if missing:
        raise LibraryMissing(
            "the dynacert Lean library is not ready, so OUT would clone or rebuild Mathlib: "
            "missing " + "; ".join(missing) + f". Build it first: cd {root} && lake exe cache "
            "get && scripts/lean-capped.sh lake build (or pass --lean PATH to a built copy, or "
            "--lean-git URL --lean-rev REV)")


def write_project(out: Path, lib: Library) -> None:
    """lakefile.toml, lake-manifest.json and lean-toolchain for the files present in `out`."""
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    (out / "lakefile.toml").write_text(lakefile(out, lib))
    tc = (Path(lib.path) / "lean-toolchain") if lib.path else None
    if tc and tc.is_file():
        shutil.copy(tc, out / "lean-toolchain")
    man = manifest(lib)
    if man is not None:
        (out / "lake-manifest.json").write_text(json.dumps(man, indent=1) + "\n")
    gi = out / ".gitignore"
    if not gi.exists():
        gi.write_text(".lake/\n")


def build(out: Path, memory: str = "8G", targets: list[str] | None = None,
          timeout: float | None = None) -> Run:
    """`lake build`, one lean_lib at a time in build order (each capped run checks one
    module, so a large certificate split into modules never runs as one process)."""
    targets = targets or libs(out)
    outs, secs = [], 0.0
    for t in targets:
        r = lake(["build", t], Path(out), memory, timeout)
        outs.append(f"== lake build {t} ({r.seconds:.0f} s)\n{r.out}")
        secs += r.seconds
        if not r.ok:
            return Run(False, r.code, "\n".join(outs), secs, r.killed_for_memory)
    return Run(True, 0, "\n".join(outs), secs)


AXIOMS_OK = {"propext", "Classical.choice", "Quot.sound"}


def axioms(out: Path, theorem: str = "certified", memory: str = "8G") -> tuple[list[str], str]:
    """`#print axioms` of `theorem` (imports Cert): (axiom names, raw output)."""
    probe = Path(out) / "backend" / "Axioms.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text(f"import Cert\n#print axioms {theorem}\n")
    r = lake(["env", "lean", str(probe.relative_to(out))], Path(out), memory)
    import re
    names = []
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", r.out, re.S)
    if m:
        names = [a.strip() for a in m.group(1).split(",") if a.strip()]
    elif "does not depend on any axioms" in r.out:
        names = []
    return names, r.out
