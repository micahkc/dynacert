"""Verdicts per guarantee (DynaCert 2.0 spec, "Validation and verdicts").

For a guarantee with limit L and tolerance s, a certified bound b and the worst run found a
bracket the true worst-case margin m* = (L - sup|y|)/s:

    (L - b)/s  <=  m*  <=  (L - a)/s

Proved when the lower end is >= 0, violated when the upper end is < 0, undecided otherwise.
For `Lower` guarantees the signs flip: the margin is (y - L)/s.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from .spec.sets import Bound, Guarantee, Lower, Upper

DEFAULT_TOLERANCE = 1      # open decision 12; recommendation: 1, as in the Requirements library


class Verdict(str, Enum):
    PROVED = "proved"
    VIOLATED = "violated"
    UNDECIDED = "undecided"


#: The verdict a would-be "proved" margin gets under each `--check` mode. Only `kernel`
#: (every fact decided by the Lean kernel) earns the plain "proved".
PROVED_AS = {"kernel": "proved", "native": "proved (native)",
             "none": "certified (not kernel-checked)"}
PROVED_LABELS = frozenset(PROVED_AS.values())


def proved_label(check: str | None) -> str:
    return PROVED_AS[check or "kernel"]


@dataclass(frozen=True)
class Margin:
    """The interval [lo, hi] on m*; None where no evidence exists for that end."""
    lo: float | None
    hi: float | None

    @property
    def verdict(self) -> Verdict:
        if self.lo is not None and self.lo >= 0:
            return Verdict.PROVED
        if self.hi is not None and self.hi < 0:
            return Verdict.VIOLATED
        return Verdict.UNDECIDED


def margin(g: Guarantee, certified: float | None, worst: float | None) -> Margin:
    """`certified` is the kept bound b (|y| <= b, y <= b, or y >= b); `worst` is the most
    extreme value a falsification found (sup |y|, sup y, or inf y)."""
    s = float(g.tolerance if g.tolerance is not None else DEFAULT_TOLERANCE)
    L = float(g.limit)
    if isinstance(g, (Bound, Upper)):
        f = lambda v: None if v is None else (L - float(v)) / s
    elif isinstance(g, Lower):
        f = lambda v: None if v is None else (float(v) - L) / s
    else:
        raise TypeError(g)
    return Margin(f(certified), f(worst))
