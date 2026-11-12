"""DynaCert 1 (read-only, ../dynacert) as a model source and as the bound to compare with.

* ``linear_model(name)``: a certified DynaCert 1 linear example (``certs/Certs/<name>/source.mo``)
  run through DynaCert 1's rumoca export and ``pipeline.linear_problem``: the certificate
  coordinates z, ``z' = A(theta) z + B w`` with ``|w_j| <= delta_j``, ``z(0) = x0``, and the
  certified output rows. Uncertain parameters come back as polytope vertices; they are turned
  into the affine form ``A0 + sum theta_i A_i`` (``spaceex.affine_from_vertices``) for SpaceEx.
* ``lmi_bound(model, row)``: DynaCert 1's LMI search (``methods/lti``: invariant ellipsoid with
  per-channel rates, exactly rounded, PSD witnesses in rationals) on an ARCH model. ARCH inputs
  have a nonzero centre, so the search runs on the deviation from the equilibrium of the
  centre input (``x_e = -A^-1 (B u_c + c)``); the output bound is ``C x_e`` plus the
  invariant-ellipsoid bound on ``C (x - x_e)``. This is an infinite-horizon peak bound, not a
  bound over ``[0, T]``. With uncertain A (no common equilibrium) the input box is widened to
  one centred at 0 instead.

``DYNACERT_TIMINGS=0`` keeps DynaCert 1 from writing ``../dynacert/bench/timings.jsonl``; nothing
is written under ../dynacert.
"""

from __future__ import annotations

import os
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

import spaceex as sx

DC1 = Path(__file__).resolve().parents[3] / "dynacert"
OUTPUT_PICK = {"TrainCouplerForce": "F_c"}


def _dc1():
    os.environ["DYNACERT_TIMINGS"] = "0"
    if str(DC1 / "python") not in sys.path:
        sys.path.insert(0, str(DC1 / "python"))
    from dynacert import model, pipeline, spec  # noqa: F401
    from dynacert.methods import lti
    return pipeline, model, spec, lti


def problem(mo: Path, name: str):
    pipeline, model_mod, spec_mod, _ = _dc1()
    with tempfile.TemporaryDirectory() as tmp:
        w = Path(tmp)
        pipeline.run_rumoca(mo, name, pipeline.DEFAULT_TARGETS / "lean_dae", w / "lean")
        pipeline.run_rumoca(mo, name, pipeline.DEFAULT_TARGETS / "sympy_dae", w / "py")
        m = model_mod.load(w / "py" / f"{name}.py")
        src = (w / "lean" / f"{name}.lean").read_text()
        sp_ = spec_mod.from_model(m)
        return pipeline.linear_problem(m, sp_, src), sp_


def linear_model(name: str):
    import json

    d = DC1 / "certs" / "Certs" / name
    side = json.loads((d / "certified.json").read_text())
    pb, sp_ = problem(d / "source.mo", name)
    f = lambda M: np.array([[float(v) for v in r] for r in M])  # noqa: E731
    B = f(pb.B)
    deltas = np.array([float(x) for x in pb.dist_bounds])
    pick = OUTPUT_PICK.get(name, pb.outputs[0].name)
    k = [o.name for o in pb.outputs].index(pick)
    C = np.array([[float(v) for v in pb.outputs[k].row]])
    x0 = np.array([float(v) for v in pb.x0])
    params = []
    if pb.vertices is not None:
        ranges = [(float(u.lo), float(u.hi)) for u in sp_.uncertain]
        A_lo, terms = sx.affine_from_vertices([f(V) for V in pb.vertices], ranges)
        if any(len(S) > 1 for S, _ in terms):
            raise ValueError(f"{name}: A is multi-affine, not affine, in the parameters")
        A = A_lo + sum(ranges[S[0]][0] * M for S, M in terms)    # A at theta = 0
        params = [(sp_.uncertain[S[0]].name, *ranges[S[0]], M) for S, M in terms]
        verts = [f(V) for V in pb.vertices]
    else:
        A = f(pb.A)
        verts = [A]
    mdl = sx.LinearModel(name, A, B, C, x0, x0, -deltas, deltas, params=params,
                         states=[c.name for c in pb.coords],
                         inputs=list(pb.dists), outputs=[pick])
    decay = min(-max(np.linalg.eigvals(V).real) for V in verts)
    bound = Fraction(next(o["bound"] for o in side["outputs"] if o["name"] == pick))
    return mdl, {"output": 0, "output_name": pick, "certified": float(bound),
                 "theorem": side["theorem"], "decay": decay}


def lmi_bound(mdl: sx.LinearModel, row: int, n_alphas: int = 12) -> dict:
    """DynaCert 1's LMI search on an ARCH model (see module docstring). Untrusted numeric
    search plus DynaCert 1's exact rounding; no Lean here."""
    _, _, _, lti = _dc1()
    t = time.perf_counter()
    verts = mdl.vertices()
    n, m = mdl.n, mdl.B.shape[1]
    uc = (mdl.u_lo + mdl.u_hi) / 2 if m else np.zeros(0)
    ur = (mdl.u_hi - mdl.u_lo) / 2 if m else np.zeros(0)
    c = mdl.c if mdl.c is not None else np.zeros(n)
    if mdl.params:
        # the vertices have different equilibria: keep x_e = 0 and widen the input box to one
        # centred at 0 (|u_j| <= max(|lo_j|, |hi_j|), sound and conservative)
        if np.any(c):
            return {"status": "not-applicable", "reason": "uncertain A with an affine term"}
        ur = np.maximum(np.abs(mdl.u_lo), np.abs(mdl.u_hi)) if m else ur
        uc = np.zeros(m)
        xe = np.zeros(n)
    else:
        if max(np.linalg.eigvals(mdl.A).real) >= 0:
            return {"status": "not-applicable", "reason": "A is not Hurwitz (the invariant-"
                    "ellipsoid method needs a stable system)"}
        xe = -np.linalg.solve(mdl.A, mdl.B @ uc + c) if m else -np.linalg.solve(mdl.A, c)
    x0c = (mdl.x0_lo + mdl.x0_hi) / 2 - xe
    x0r = (mdl.x0_hi - mdl.x0_lo) / 2
    fr = lambda v: Fraction(float(v)).limit_denominator(10**12)  # noqa: E731
    keep = [j for j in range(m) if ur[j] > 0]
    if keep:
        Bd = [[fr(mdl.B[i, j]) for j in keep] for i in range(n)]
        deltas = [fr(ur[j]) for j in keep]
    else:  # no disturbance: one zero channel (the LMI code needs m >= 1)
        Bd = [[Fraction(0)] for _ in range(n)]
        deltas = [Fraction(0)]
    box = [i for i in range(n) if x0r[i] > 0]
    init_box = None
    if box:
        G = [[Fraction(int(i == b)) for b in box] for i in range(n)]
        init_box = (G, [fr(x0r[b]) for b in box])
    row_ = [fr(v) for v in mdl.C[row]]
    x0 = [fr(v) for v in x0c]
    As = [[[fr(v) for v in r] for r in V] for V in verts]
    alphas = lti.spectral_alphas(As, n_alphas)
    if len(As) == 1:
        cert = lti.certify_channels(As[0], Bd, deltas, x0=x0, output_rows=[row_],
                                    alphas=alphas, init_box=init_box)
    else:
        cert = lti.certify_polytopic(As, Bd, deltas, x0=x0, output_rows=[row_], alphas=alphas,
                                     init_box=init_box, symmetry=False)
    dt = time.perf_counter() - t
    if cert is None:
        return {"status": "no-certificate", "search_s": dt}
    b = float(cert.boxes[0].bound)
    ye = float(mdl.C[row] @ xe)
    return {"status": "ok", "search_s": dt, "bound_dev": b, "y_eq": ye,
            "sup": ye + b, "inf": ye - b, "alpha": float(cert.alpha), "n": n}


def float_bound(mdl: sx.LinearModel, row: int, n_alphas: int = 8) -> dict:
    """The same invariant-ellipsoid bound from the floating-point SDP alone (no exact rounding,
    no witness, not certified): shows how much of DynaCert's cost is the exact part, and how
    conservative the method is, where the exact search does not finish. Initial box handled by
    the triangle inequality: V0 <= (sqrt(c'Pc) + sum_i rho_i sqrt(g_i'Pg_i))^2."""
    _, _, _, lti = _dc1()
    t = time.perf_counter()
    n, m = mdl.n, mdl.B.shape[1]
    verts = mdl.vertices()
    if len(verts) > 1:
        return {"status": "not-run", "reason": "polytopic float fallback not implemented"}
    A = mdl.A
    if max(np.linalg.eigvals(A).real) >= 0:
        return {"status": "not-applicable", "reason": "A is not Hurwitz"}
    uc = (mdl.u_lo + mdl.u_hi) / 2 if m else np.zeros(0)
    ur = (mdl.u_hi - mdl.u_lo) / 2 if m else np.zeros(0)
    c = mdl.c if mdl.c is not None else np.zeros(n)
    xe = -np.linalg.solve(A, (mdl.B @ uc if m else 0) + c)
    keep = [j for j in range(m) if ur[j] > 0]
    B = mdl.B[:, keep] if keep else np.zeros((n, 1))
    d2 = ur[keep] ** 2 if keep else np.zeros(1)
    x0c = (mdl.x0_lo + mdl.x0_hi) / 2 - xe
    x0r = (mdl.x0_hi - mdl.x0_lo) / 2
    r = mdl.C[row]
    best = None
    for a in lti.spectral_alphas([A], n_alphas):
        sol = lti._solve_channel_lmi(A, B, float(a), d2)
        if sol is None:
            continue
        P, g = sol
        P = (P + P.T) / 2
        v0 = (np.sqrt(x0c @ P @ x0c) + np.sum(x0r * np.sqrt(np.diag(P)))) ** 2
        level = max(float(np.dot(g, d2)) / a, v0)
        b = float(np.sqrt(level * (r @ np.linalg.solve(P, r))))
        if best is None or b < best[0]:
            best = (b, float(a))
    dt = time.perf_counter() - t
    if best is None:
        return {"status": "no-certificate", "search_s": dt}
    ye = float(r @ xe)
    return {"status": "ok", "search_s": dt, "bound_dev": best[0], "y_eq": ye,
            "sup": ye + best[0], "inf": ye - best[0], "alpha": best[1], "certified": False}
