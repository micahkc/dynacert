"""Where DynaCert 2's rumoca is (docs/rumoca-dynacert-v2.md).

DynaCert 2 needs a rumoca build with `Model.provenance()` (rumoca branch `dynacert-upstream`,
worktree `../rumoca/rumoca-dynacert-up`): its Python binding and its CLI. The code-generation
targets (`dynacert_sem`, `sympy_dae`, `lean_dae`) are DynaCert's own, in `rumoca-targets/` of
this repository. It never uses or changes DynaCert 1's installed binding (`~/.local`, rumoca
0.10.3).

Environment (all optional):

* `DYNACERT_RUMOCA_V2=<rumoca worktree>`: the CLI (`target/msl-fast/rumoca`, else
  `target/debug/rumoca`) and the binding (`target/dynacert-py`) are taken from it. Without it,
  `../rumoca/rumoca-dynacert-up` next to this checkout is used when it has a built binding;
* `DYNACERT_RUMOCA` (CLI binary), `DYNACERT_TARGETS` (target directory, default
  `<repo>/rumoca-targets`) and `PYTHONPATH=<worktree>/target/dynacert-py` (binding) override
  the parts separately.

`ensure()` puts the binding first on `sys.path` (before anything imports `rumoca`), exports
`DYNACERT_RUMOCA`/`DYNACERT_TARGETS` for `dynacert.frontend`, and checks all three; it raises
`RumocaMissing` saying what to set.
"""

from __future__ import annotations

import os
import sys
from pathlib import Path


class RumocaMissing(RuntimeError):
    pass


HELP = ("set DYNACERT_RUMOCA_V2 to the rumoca-dynacert-up worktree (or DYNACERT_RUMOCA and "
        "PYTHONPATH=<worktree>/target/dynacert-py); see docs/rumoca-dynacert-v2.md")

_done = None


REPO = Path(__file__).resolve().parents[3]
#: Where DynaCert 2's rumoca worktree sits next to this checkout (used when no variable is
#: set): <repo>/../rumoca/rumoca-dynacert-up.
SIBLING = REPO.parent / "rumoca" / "rumoca-dynacert-up"
#: DynaCert's own code-generation targets.
TARGETS = REPO / "rumoca-targets"


def _cli(w: Path) -> Path:
    """The worktree's CLI: the optimized `msl-fast` build if there is one, else the debug one."""
    fast = w / "target" / "msl-fast" / "rumoca"
    return fast if fast.is_file() else w / "target" / "debug" / "rumoca"


def paths() -> dict:
    w = os.environ.get("DYNACERT_RUMOCA_V2")
    if not w and not os.environ.get("DYNACERT_RUMOCA") and \
            (SIBLING / "target" / "dynacert-py").is_dir():
        w = str(SIBLING)
    W = Path(w) if w else None
    return {
        "worktree": W,
        "bin": Path(os.environ["DYNACERT_RUMOCA"]) if os.environ.get("DYNACERT_RUMOCA") else (
            _cli(W) if W else None),
        "targets": Path(os.environ["DYNACERT_TARGETS"]) if os.environ.get("DYNACERT_TARGETS")
        else TARGETS,
        "python": W / "target" / "dynacert-py" if W else None,
    }


def ensure() -> dict:
    """Check and activate DynaCert 2's rumoca; returns the paths."""
    global _done
    if _done is not None:
        return _done
    p = paths()
    if p["python"] is not None and p["python"].is_dir():
        old = sys.modules.get("rumoca")
        if old is not None and not str(old.__file__ or "").startswith(str(p["python"])):
            # DynaCert 1's binding was imported first (another module, a test): drop it, so
            # the import below loads DynaCert 2's (a different extension file)
            for name in [m for m in sys.modules if m == "rumoca" or m.startswith("rumoca.")]:
                del sys.modules[name]
        if str(p["python"]) not in sys.path:
            sys.path.insert(0, str(p["python"]))
    missing = []
    if p["bin"] is None or not p["bin"].is_file():
        missing.append(f"the rumoca CLI ({p['bin'] or 'DYNACERT_RUMOCA unset'})")
    if p["targets"] is None or not (p["targets"] / "dynacert_sem").is_dir():
        missing.append(f"the dynacert_sem target ({p['targets'] or 'DYNACERT_TARGETS unset'})")
    try:
        import rumoca
        if not hasattr(rumoca.Model, "provenance"):
            missing.append(f"a rumoca binding with Model.provenance() (found {rumoca.__file__})")
    except ImportError:
        missing.append("the rumoca Python binding")
    if missing:
        raise RumocaMissing("DynaCert 2's rumoca is missing: " + "; ".join(missing) + ". " + HELP)
    os.environ["DYNACERT_RUMOCA"] = str(p["bin"])
    os.environ["DYNACERT_TARGETS"] = str(p["targets"])
    fe = sys.modules.get("dynacert.frontend")      # read its defaults at import time
    if fe is not None:
        fe.DEFAULT_TARGETS = Path(p["targets"])
    p["version"] = describe(p)
    _done = p
    return p


def describe(p: dict) -> str:
    """`rumoca <version> (<branch>@<commit>[+dirty], <worktree>)`."""
    import subprocess
    try:
        v = subprocess.run([str(p["bin"]), "--version"], capture_output=True, text=True,
                           timeout=30).stdout.strip() or "rumoca"
    except OSError:
        v = "rumoca"
    w = p.get("worktree") or Path(p["bin"]).resolve().parents[2]

    def git(*a):
        try:
            r = subprocess.run(["git", "-C", str(w), *a], capture_output=True, text=True,
                               timeout=30)
            return r.stdout.strip() if r.returncode == 0 else ""
        except OSError:
            return ""
    branch, sha = git("rev-parse", "--abbrev-ref", "HEAD"), git("rev-parse", "--short=10", "HEAD")
    dirty = "+dirty" if git("status", "--porcelain", "--untracked-files=no") else ""
    return f"{v} ({branch or '?'}@{sha or '?'}{dirty}, {w})" if sha else f"{v} ({w})"
