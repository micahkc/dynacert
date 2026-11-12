"""The method contract (DynaCert 2.0 spec, "Methods").

A method is a plugin with three functions. `applies` and `search` are untrusted; `emit`
produces Cert.lean, which the kernel checks against the Spec.lean generated from the spec model
alone, so nothing a method returns can weaken the claim.

Emitting Lean waits on the claim generator (research items R1, R3, R4); until then `emit` may
raise `NotImplementedError`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Protocol

from ..model import Model
from ..spec.sets import Spec


@dataclass
class Applies:
    """Yes, or no with a reason the user can read ("no atom for exp")."""
    ok: bool
    reason: str = ""

    def __bool__(self) -> bool:
        return self.ok

    @classmethod
    def no(cls, reason: str) -> "Applies":
        return cls(False, reason)


YES = Applies(True)


@dataclass
class Candidate:
    """Untrusted proof data from `search`.

    `bounds` maps a guarantee id (`Guarantee.id`) to the bound this candidate would prove for
    it: for `Bound`, b with |y| <= b; for `Upper`/`Lower`, the one-sided value. Exact rationals
    once rounded. `data` holds method-specific matrices, multipliers, levels and regions."""
    method: str
    bounds: dict[str, Fraction]
    data: dict[str, Any] = field(default_factory=dict)
    search_seconds: float = 0.0
    notes: list[str] = field(default_factory=list)


class Method(Protocol):
    name: str
    cost: int          # portfolio order: cheapest first

    def applies(self, model: Model, spec: Spec) -> Applies: ...

    def search(self, model: Model, spec: Spec) -> Candidate | None: ...

    def emit(self, candidate: Candidate, model: Model, spec: Spec) -> str:
        """Cert.lean text: rational data plus wiring from the fixed tactic vocabulary."""
        ...


REGISTRY: dict[str, Method] = {}


def register(method: Method) -> Method:
    REGISTRY[method.name] = method
    return method


def portfolio() -> list[Method]:
    """Every registered method, cheapest first."""
    return sorted(REGISTRY.values(), key=lambda m: (m.cost, m.name))
