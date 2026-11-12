"""The verification spec as data: assumption sets and guarantees.

One class per row of the semantics table (DynaCert 2.0 spec, "Specification files"). The
Modelica library (`modelica/DynaCert`) has one block per class with the same parameter names;
`dynacert.spec.read` fills these from a compiled spec model. Everything here is untrusted: the
claim in Spec.lean is generated from the spec model, never from these objects. Validators,
methods and reports read them.

`target` is the plant-side name the block is bound to, as a flattened Modelica name
(`plant.c`, `plant.d[2]`, or an expression name for a guarantee's `u`).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Sequence, Union

Num = Union[Fraction, float, int]
Vec = Sequence[Num]


# ---- assumptions -------------------------------------------------------------------------

@dataclass(frozen=True)
class Interval:
    """For every constant value in [min, max]."""
    name: str
    target: str
    min: Num
    max: Num
    nominal: Num


@dataclass(frozen=True)
class VaryingInterval:
    """For every signal c(t) staying in [min, max]."""
    name: str
    target: str
    min: Num
    max: Num


@dataclass(frozen=True)
class Box:
    """x(0) in the box, per component. `targets[i]` is the state bound to component i."""
    name: str
    targets: tuple[str, ...]
    min: tuple[Num, ...]
    max: tuple[Num, ...]
    nominal: tuple[Num, ...]


@dataclass(frozen=True)
class PeakBounded:
    """|d_i(t)| <= bound_i for all t (measurable, L-infinity)."""
    name: str
    targets: tuple[str, ...]
    bound: tuple[Num, ...]


@dataclass(frozen=True)
class BallBounded:
    """||d(t)||_2 <= radius for all t."""
    name: str
    targets: tuple[str, ...]
    radius: Num


@dataclass(frozen=True)
class Reference:
    """r continuous, each derivative given by the next output, r(0) = start.

    `targets[k]` is bound to the k-th derivative, k = 0..order; the last one is free."""
    name: str
    targets: tuple[str, ...]
    order: int
    start: tuple[Num, ...]


@dataclass(frozen=True)
class ReferenceEnvelope:
    """Each derivative of r stays within its bound: |r^(k)(t)| <= bounds[k]."""
    name: str
    reference: str
    bounds: tuple[Num, ...]


Assumption = Union[Interval, VaryingInterval, Box, PeakBounded, BallBounded, Reference,
                   ReferenceEnvelope]


# ---- guarantees --------------------------------------------------------------------------

@dataclass(frozen=True)
class Bound:
    """|y(t)| <= limit on [0, T)."""
    name: str
    target: str
    limit: Num
    id: str
    tolerance: Num | None = None


@dataclass(frozen=True)
class Upper:
    """y(t) <= limit."""
    name: str
    target: str
    limit: Num
    id: str
    tolerance: Num | None = None


@dataclass(frozen=True)
class Lower:
    """y(t) >= limit."""
    name: str
    target: str
    limit: Num
    id: str
    tolerance: Num | None = None


Guarantee = Union[Bound, Upper, Lower]


# ---- the spec ----------------------------------------------------------------------------

@dataclass
class Spec:
    """A compiled spec model: the plant instance, its assumptions and guarantees.

    `horizon` is None for "every T"; a finite value restricts the claim to [0, horizon].
    `library_version` is the DynaCert Modelica library version the spec was written against.
    `sampling` and `expressions`: see the field comments."""
    model: str                      # spec model name, e.g. "ClosedLoopTracking"
    source: str                     # path of the .mo file holding it
    plant: str                      # plant instance name, e.g. "plant"
    plant_class: str                # e.g. "ClosedLoop"
    assumptions: list[Assumption] = field(default_factory=list)
    guarantees: list[Guarantee] = field(default_factory=list)
    horizon: Num | None = None
    library_version: str = ""
    # Added by D2 (additive): Monte Carlo sampling law per assumption name ("Uniform",
    # "Vertices", "Normal"; untrusted, never part of the claim), and for each guarantee whose
    # target is not a plant variable, its expression in plant-side names
    # (`{"e.u": "plant.x - plant.x_ref"}`).
    sampling: dict = field(default_factory=dict)
    expressions: dict = field(default_factory=dict)

    def of(self, cls):
        return [a for a in (*self.assumptions, *self.guarantees) if isinstance(a, cls)]
