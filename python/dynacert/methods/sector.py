"""sector and compose: nonlinear tube certificates with sector multipliers (DynaCert 1 port).

`sector`: the joint invariant-ellipsoid certificate of "Where to Tear" (Condie), §V: exact
linear part, residual channels with sector multipliers or peak bounds on a region, LMI (8),
and Algorithm 1's region fixed point with one ellipsoid per bounded signal (Lemma 1), then
exact rounding (`certify_grow`).

`compose`: the same certificate decomposed with quadratic supply rates (§VI, Proposition 1):
the cut is chosen from the coupling structure and screened with Proposition 2; block LMIs are
solved by consensus ADMM (one central SDP when ADMM does not close).

v1 (as DynaCert 1): scalar variables, no uncertain parameters, references or initial sets;
every input a disturbance; guaranteed outputs must be states.
"""

from __future__ import annotations

import time
from types import SimpleNamespace

from .common import SearchMethod, cached, candidate, view
from .contract import YES, Applies, Candidate, register
from .search import cuts as C
from .search import sector as S


def sector_problem(model, spec) -> S.SectorProblem:
    """DynaCert 1's `sector.extract` on the spec view (cached; raises `SectorError`)."""
    return cached(model, spec, "sector_problem",
                  lambda: S.extract(SimpleNamespace(model=model, spec=view(model, spec))))


def _applies_common(model, spec) -> Applies:
    if not spec.guarantees:
        return Applies.no("nothing to certify: the spec has no guarantees")
    try:
        sp_ = sector_problem(model, spec)
    except (S.SectorError, ValueError, KeyError) as e:
        return Applies.no(str(e))
    if not sp_.channels:
        return Applies.no("the closed loop is linear: no residual channels (use lmi)")
    return YES


def describe(sp_) -> str:
    sec = [str(c.expr) for c in sp_.channels if c.kind == "sector"]
    bnd = [str(c.expr) for c in sp_.channels if c.kind == "bounded"]
    return (f"{len(sp_.channels)} residual channels: sector {', '.join(sec) or '-'}; "
            f"bounded {', '.join(bnd) or '-'}; region on "
            + ", ".join(c.name for c in sp_.coords))


def _data(sp_, res, cert, parts) -> dict:
    return {
        "states": sp_.states, "parts": [[sp_.states[i] for i in p] for p in parts],
        "region": {c.name: r for c, r in zip(sp_.coords, cert.region)},
        "gains": cert.gains, "betas": cert.betas,
        "channels": [{"kind": ch.kind, "expr": str(ch.expr)} for ch in sp_.channels],
        "members": [{"objective": em.name, "alpha": em.alpha, "level": em.level,
                     "outer": em.outer} for em in cert.members],
        "fixed_point": {"iterations": res.iterations, "history": res.history},
        "problem": sp_, "certificate": cert, "search_result": res,
    }


class Sector(SearchMethod):
    name = "sector"
    cost = 40

    def __init__(self, max_iter: int = 40):
        self.max_iter = max_iter
        self.last_failure = ""

    def applies(self, model, spec) -> Applies:
        return _applies_common(model, spec)

    def search(self, model, spec) -> Candidate | None:
        t0 = time.time()
        sp_ = sector_problem(model, spec)
        parts = [list(range(sp_.n))]
        res = S.region_fixed_point(sp_, parts, max_iter=self.max_iter)
        if not res.ok:
            self.last_failure = f"no certificate: {res.message}"
            return None
        cert, res = S.certify_grow(sp_, res, parts)
        if cert is None:
            self.last_failure = "the certificate did not survive exact rounding"
            return None
        out = {name: b.bound for (name, _, _), b in zip(sp_.outputs, cert.output_boxes)}
        return candidate(self.name, model, spec, out, _data(sp_, res, cert, parts), t0,
                         [describe(sp_)])


class Compose(Sector):
    name = "compose"
    cost = 45

    def __init__(self, max_iter: int = 40, solver: str = "admm", admm_iters: int = 80,
                 rho: float = 1.0, cut: str | None = None):
        super().__init__(max_iter)
        self.solver, self.admm_iters, self.rho, self.cut = solver, admm_iters, rho, cut

    def _cut(self, model, spec):
        sp_ = sector_problem(model, spec)

        def build():
            g, cands = C.candidates(sp_)
            if self.cut:
                parts = C.parse_cut(sp_, self.cut)
                s, w = C.cut_weight(g, parts)
                chosen = C.Candidate(parts, "user", s, w, C.screen(sp_, parts))
            else:
                chosen = C.choose(sp_, cands)
            return g, cands, chosen
        return cached(model, spec, f"compose_cut:{self.cut}", build)

    def applies(self, model, spec) -> Applies:
        ok = _applies_common(model, spec)
        if not ok:
            return ok
        sp_ = sector_problem(model, spec)
        _, cands, chosen = self._cut(model, spec)
        if chosen is None or len(chosen.parts) < 2:
            lines = "; ".join(
                f"{c.label(sp_.states)}: Proposition 2 {'accepts' if c.feasible else 'rejects'}"
                for c in cands[:6])
            return Applies.no("no cut passes Proposition 2 (no block-diagonal P with "
                              "AᵀP + PA ≺ 0)" + (f" [{lines}]" if lines else ""))
        if chosen.feasible is False:
            return Applies.no(f"cut {chosen.label(sp_.states)} fails Proposition 2: no "
                              "block-diagonal certificate exists across it")
        return YES

    def search(self, model, spec) -> Candidate | None:
        t0 = time.time()
        sp_ = sector_problem(model, spec)
        _, cands, chosen = self._cut(model, spec)
        parts = chosen.parts
        res = S.region_fixed_point(sp_, parts, max_iter=self.max_iter)
        if not res.ok:
            self.last_failure = f"no certificate: {res.message}"
            return None
        blocks, ifaces = S.build_blocks(sp_, parts)
        gains, betas = S.constants(sp_, res.region)
        members, admm_stats = None, None
        if self.solver == "admm":
            members, admm_stats = [], []
            for mb in res.members:
                r = C.admm(sp_, parts, gains, betas, mb.name, mb.row, mb.alpha,
                           iters=self.admm_iters, rho=self.rho)
                if r.member is None:      # ADMM did not close: one central SDP
                    members, admm_stats = None, None
                    break
                members.append(r.member)
                admm_stats.append({"objective": mb.name, "iterations": r.iterations,
                                   "seconds": round(r.seconds, 2),
                                   "support_admm": r.member.support})
        if members is None:
            cert, res = S.certify_grow(sp_, res, parts)
        else:
            cert = S.certify_exact(sp_, res, parts, members=members)
        if cert is None:
            self.last_failure = "the certificate did not survive exact rounding"
            return None
        out = {name: b.bound for (name, _, _), b in zip(sp_.outputs, cert.output_boxes)}
        data = _data(sp_, res, cert, parts) | {
            "cut": [[sp_.states[i] for i in p] for p in parts],
            "candidates": [{"cut": c.label(sp_.states), "source": c.source,
                            "strong_cut": c.strong_cut, "weak_cut": c.weak_cut,
                            "proposition2": c.feasible} for c in cands],
            "interfaces": ifaces, "admm": admm_stats}
        return candidate(self.name, model, spec, out, data, t0,
                         [describe(sp_), f"cut {chosen.label(sp_.states)}"])


SECTOR = register(Sector())
COMPOSE = register(Compose())
