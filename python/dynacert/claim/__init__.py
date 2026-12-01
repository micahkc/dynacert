"""The claim generator (D15): plant + spec -> `Problem` -> Spec.lean.

    from dynacert import claim
    c = claim.build("examples/aerospace/Rdd2HoverSpec.mo", "examples/aerospace/Rdd2Hover.mo")
    text = claim.spec_lean(c)          # the whole Spec.lean
    c.problem                          # the `Problem` (python mirror of Dynacert.Sem.Problem)

Recognition of spec blocks is by class provenance (`provenance.py`); the translation is in
`build.py`; the rendering in `render.py`.
"""

from .build import Claim, ClaimError, build
from .problem import Expr, Guarantee, Problem
from .render import docstring, spec_lean

__all__ = ["Claim", "ClaimError", "Expr", "Guarantee", "Problem", "build", "docstring",
           "spec_lean"]
