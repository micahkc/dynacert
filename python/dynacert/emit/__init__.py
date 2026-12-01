"""D16: Cert.lean from a method `Candidate` and the claim's `Problem`.

    emit(candidate, claim, model=None, spec=None) -> str        # the Cert.lean text
    emit_with_bounds(...) -> (str, {guarantee id: certified bound})

`claim` is a `claim.build.Claim` or a bare `claim.problem.Problem`. `model` is the `Model` the
search ran on (rumoca's sympy export, with algebraic variables); it maps the candidate's
names and channels onto the Problem (`mapping.ModelMap`). When omitted, the candidate must
come from a search on `bridge.to_model_spec(problem)` (same names as the Problem).

The generated file imports `Spec` (the claim generator's Spec.lean, top-level `def problem`)
and `Dynacert.QC.Methods`, and ends in `theorem certified : problem.Claim`. Nothing here is
trusted: every number is re-checked by the kernel (`decide +kernel`), the link by `simp only`
and `ring` over the Problem's own expression trees.
"""

from __future__ import annotations

from .qc import EmitError

EMITTERS = ("lmi", "sector", "compose")


def _problem(claim):
    return getattr(claim, "problem", claim)


CHECKS = ("kernel", "native", "none")


def native(text):
    """The same certificate with every `decide +kernel` fact closed by `native_decide`
    (`--check native`): identical data and wiring, compiler-trusted numeric checks."""
    def tr(t):
        return t.replace("by decide +kernel", "by native_decide").replace(
            "decide +kernel", "native_decide")
    mods = getattr(text, "modules", None)
    if mods is None:
        return tr(text)
    from .sector import CertText
    return CertText(tr(str(text)), {k: tr(v) for k, v in mods.items()})


def emit_with_bounds(candidate, claim, model=None, spec=None, check="kernel", **kw):
    """`check`: "kernel" (default) or "none" give the kernel form (`decide +kernel`);
    "native" renders the same facts with `native_decide`."""
    if check not in CHECKS:
        raise ValueError(f"check must be one of {CHECKS}")
    text, bounds = _emit(candidate, claim, model, spec, **kw)
    return (native(text) if check == "native" else text), bounds


def _emit(candidate, claim, model=None, spec=None, **kw):
    P = _problem(claim)
    m = candidate.method
    if m == "lmi":
        from . import lmi
        return lmi.emit(candidate, P, model, **kw)
    if m in ("sector", "compose"):
        from . import sector
        return sector.emit(candidate, P, model, **kw)
    raise NotImplementedError(f"emit: method {m} has no emitter yet")


def emit(candidate, claim, model=None, spec=None, check="kernel", **kw) -> str:
    return emit_with_bounds(candidate, claim, model, spec, check=check, **kw)[0]


__all__ = ["emit", "emit_with_bounds", "EmitError", "EMITTERS"]
