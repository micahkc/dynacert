"""Certified bounds from DynaCert 1's certificate store (`certs/Certs/<Model>/`).

DynaCert 1 annotations carry no limit: `certify` asked for the tightest bound a method could
prove. A DynaCert 2 guarantee needs a limit, so the converter takes the bound DynaCert 1
proved, in this order:

1. `certificates.json` `kept`: per output the tightest bound among the certificates whose source
   hash is current, and the method that proved it;
2. a method sidecar with `bounds` or `outputs[].bound` (`certified.json` for lmi before the
   index existed, `funnel.json`, ...).

Each bound comes back with where it came from and whether the certificate is about the current
example text (`source.mo` in the certificate directory equal to the example file).
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


@dataclass
class OldBound:
    output: str
    bound: Fraction
    method: str
    source: str        # file the bound was read from, relative to the DynaCert 1 repo
    current: bool | None  # certificate source equals the example (None: unknown)


def _read(p: Path):
    try:
        return json.loads(p.read_text())
    except (OSError, ValueError):
        return None


def source_hash(text: str, model: str) -> str:
    return hashlib.sha256((text + "\0" + model).encode()).hexdigest()


def old_bounds(certs_root: Path, model: str, example: Path | None) -> dict[str, OldBound]:
    """Per certified output name (flattened, e.g. `z1.T`, `th[2]`): the old bound."""
    d = Path(certs_root) / model.split(".")[-1]
    if not d.is_dir():
        return {}
    repo = Path(certs_root).parent.parent
    current = None
    src = d / "source.mo"
    if example is not None and src.exists():
        current = src.read_text() == Path(example).read_text()

    def rel(p: Path) -> str:
        try:
            return str(p.relative_to(repo))
        except ValueError:
            return str(p)

    out: dict[str, OldBound] = {}
    idx = _read(d / "certificates.json")
    if isinstance(idx, dict) and isinstance(idx.get("kept"), dict):
        cur = current
        if cur is None and example is not None:
            h = source_hash(Path(example).read_text(), model.split(".")[-1])
            cur = h == idx.get("source_hash")
        for o, k in idx["kept"].items():
            out[o] = OldBound(o, Fraction(str(k["bound"])), k.get("method", "?"),
                              rel(d / "certificates.json") + " (kept)", cur)
        if out:
            return out
    for side in sorted(d.glob("*.json")):
        if side.name == "certificates.json":
            continue
        s = _read(side)
        if not isinstance(s, dict):
            continue
        method = s.get("method", side.stem)
        pairs = []
        if isinstance(s.get("bounds"), dict):
            pairs = list(s["bounds"].items())
        elif isinstance(s.get("outputs"), list):
            pairs = [(o["name"], o["bound"]) for o in s["outputs"]
                     if isinstance(o, dict) and "bound" in o]
        for o, b in pairs:
            b = Fraction(str(b))
            if o not in out or b < out[o].bound:
                out[o] = OldBound(o, b, method, rel(side), current)
    return out
