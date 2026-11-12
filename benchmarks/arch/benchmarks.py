"""The ARCH-COMP AFF (linear) benchmarks compared against, and selected DynaCert 1 models.

Each benchmark is a :class:`Bench`: a :class:`spaceex.LinearModel` (matrices, initial box, input
box, horizon) plus the quantity compared: the bound on one output over ``[0, T]``.

ARCH models (matrices from the published files of the ARCH-COMP AFF category, as shipped with
CORA's ARCH repeatability package; ``fetch.py`` downloads them and writes ``models/*.xml``):

* BLDF01 / BLDC01: Building (48 states), time-varying / constant input u in [0.8, 1];
  x1..x10 in [2e-4, 2.5e-4], x25 in [-1e-4, 1e-4], others 0; T = 20; y1 = x25.
  Specs: BDS01 y1 <= 5.1e-3, BDU01 y1 <= 4e-3 (violated).
* ISSF01: International Space Station (270 states, 3 time-varying inputs), x in
  [-1e-4, 1e-4]^270, u in [0,0.1] x [0.8,1] x [0.9,1], T = 20; y3. Specs ISS01 |y3| <= 7e-4,
  ISU01 |y3| <= 5e-4 (violated).
* HEAT01: Heat3D 5x5x5 (125 states, no input), initial hot corner block, T = 40; centre
  temperature. Spec: <= 0.10369885 (the reported maximum is 0.10369).
* PLAN01: Platoon (9 states), A switches nondeterministically (time-varying) between the
  communicating and the non-communicating matrix, u in [-9, 1], x(0) = 0, T = 20 (ARCH runs to
  T = 50 and beyond); bound on -x1 (spec x1, x4, x7 >= -50 is checked on all three in ARCH;
  we compare x1).

DynaCert 1 models (read-only from ../dynacert/certs, via DynaCert 1's linear problem), with the
horizon chosen to cover the transient (10 / decay rate).
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np

import spaceex as sx

HERE = Path(__file__).resolve().parent
MODELS = HERE / "models"


@dataclass
class Bench:
    name: str
    model: sx.LinearModel
    output: int                    # row of C
    quantity: str                  # "max" (sup y), "min" (-inf y reported as sup -y), "maxabs"
    spec: str = ""
    cora: dict = field(default_factory=dict)    # CORA reach options
    jr: dict = field(default_factory=dict)      # JuliaReach options
    dynacert: dict = field(default_factory=dict)
    source: str = "ARCH-COMP AFF"


def _box(n, ranges):
    lo, hi = np.zeros(n), np.zeros(n)
    for idx, a, b in ranges:
        for i in idx:
            lo[i], hi[i] = a, b
    return lo, hi


def load_xml(name: str, **kw) -> sx.LinearModel:
    p = MODELS / f"{name}.xml"
    return sx.parse_xml(p.read_text(encoding="iso-8859-1"), name=name, **kw)


def building(constant_input: bool) -> Bench:
    m = load_xml("building48")
    lo, hi = _box(m.n, [(range(0, 10), 2e-4, 2.5e-4), ([24], -1e-4, 1e-4)])
    if not constant_input:
        mdl = sx.LinearModel("BLDF01", m.A, m.B, m.C, lo, hi, [0.8], [1.0], T=20.0)
        name = "BLDF01"
    else:  # u constant: an extra state u' = 0, u(0) in [0.8, 1]
        n = m.n
        A = np.zeros((n + 1, n + 1))
        A[:n, :n], A[:n, n] = m.A, m.B[:, 0]
        C = np.hstack([m.C, np.zeros((m.C.shape[0], 1))])
        mdl = sx.LinearModel("BLDC01", A, np.zeros((n + 1, 0)), C, np.append(lo, 0.8),
                             np.append(hi, 1.0), T=20.0, states=m.states + ["u1"])
        name = "BLDC01"
    return Bench(name, mdl, 0, "max", "BDS01: y1 <= 5.1e-3; BDU01: y1 <= 4e-3",
                 cora={"alg": "standard", "timeStep": 0.01, "taylorTerms": 10, "zonotopeOrder": 20},
                 jr={"alg": "LGG09", "delta": 0.002},
                 dynacert={"input": "time-varying", "constant_input_equivalent": constant_input})


def iss() -> Bench:
    m = load_xml("iss270")
    mdl = sx.LinearModel("ISSF01", m.A, m.B, m.C, np.full(m.n, -1e-4), np.full(m.n, 1e-4),
                         [0, 0.8, 0.9], [0.1, 1.0, 1.0], T=20.0)
    return Bench("ISSF01", mdl, 2, "maxabs", "ISS01: |y3| <= 7e-4; ISU01: |y3| <= 5e-4",
                 cora={"alg": "skip", "reason": "not run: CORA stores every reachable set; at "
                       "n = 270 this exceeds the 8 GB per-run memory rule"},
                 jr={"alg": "LGG09", "delta": 6e-4})   # the ARCH JuliaReach step


def heat01() -> Bench:
    m = load_xml("heat3d125")
    n, s = m.n, 5
    x0 = np.zeros(n)
    for z in range(0, int(round(0.2 * s)) + 1):
        for y in range(0, int(round(0.2 * s)) + 1):
            for x in range(0, int(round(0.4 * s)) + 1):
                x0[x + y * s + z * s * s] = 1.0
    C = np.zeros((1, n))
    C[0, (n + 1) // 2 - 1] = 1.0
    mdl = sx.LinearModel("HEAT01", m.A, np.zeros((n, 0)), C, 0.9 * x0, 1.1 * x0, T=40.0)
    return Bench("HEAT01", mdl, 0, "max", "y <= 0.10369885 + 1e-4",
                 cora={"alg": "skip", "reason": "not rerun under the memory cap (n = 125); "
                       "an earlier uncapped run gave 0.1037 in 109 s (adaptive, error 1e-4)"},
                 jr={"alg": "LGG09", "delta": 0.02})


PLATOON_AC = [
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0, 0],
    [1.605, 4.868, -3.5754, -0.8198, 0.427, -0.045, -0.1942, 0.3626, -0.0946],
    [0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, -1, 0, 0, 0],
    [0.8718, 3.814, -0.0754, 1.1936, 3.6258, -3.2396, -0.595, 0.1294, -0.0796],
    [0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, -1],
    [0.7132, 3.573, -0.0964, 0.8472, 3.2568, -0.0876, 1.2726, 3.072, -3.1356]]
PLATOON_AN = [
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0, 0],
    [1.605, 4.868, -3.5754, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 1.1936, 3.6258, -3.2396, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, -1],
    [0.7132, 3.573, -0.0964, 0.8472, 3.2568, -0.0876, 1.2726, 3.072, -3.1356]]


def plan01() -> Bench:
    m = load_xml("platoon9", param_ranges={"theta": (0.0, 1.0)})
    mdl = sx.LinearModel("PLAN01", m.A, m.B, -np.eye(9)[[0]], np.zeros(9), np.zeros(9),
                         [-9.0], [1.0], params=m.params, T=20.0, time_varying_params=True)
    return Bench("PLAN01", mdl, 0, "max", "x1, x4, x7 >= -50 (here: sup -x1)",
                 cora={"alg": "linParamSys", "timeStep": 0.01, "zonotopeOrder": 200,
                       "taylorTerms": 3},
                 jr={"alg": "interval-matrix", "delta": 0.01})


def platoon_model() -> sx.LinearModel:
    """A(theta) = A_n + theta (A_c - A_n), theta(t) in [0, 1] (written to models/platoon9.xml)."""
    An, Ac = np.array(PLATOON_AN, float), np.array(PLATOON_AC, float)
    B = np.zeros((9, 1))
    B[1, 0] = 1.0
    return sx.LinearModel("platoon9", An, B, np.eye(9)[[0, 3, 6]], np.zeros(9), np.zeros(9),
                          [-9.0], [1.0], params=[("theta", 0.0, 1.0, Ac - An)], T=20.0,
                          time_varying_params=True)


# --- DynaCert 1 models -----------------------------------------------------------------------

DC1_MODELS = ["ClosedLoop", "TrainCouplerForce", "CartRingUncertain"]


def dc1(name: str) -> Bench:
    import dc1 as d1

    mdl, info = d1.linear_model(name)
    s = info["decay"]
    mdl.T = float(min(200.0, round(10.0 / s, 1)))
    return Bench(name, mdl, info["output"], "maxabs", f"DynaCert 1 certified |{info['output_name']}|"
                 f" <= {info['certified']:.6g} (all t >= 0)",
                 # fixed step: CORA's 'adaptive' with a tight absolute error on a long horizon
                 # keeps shrinking the step and storing sets (ClosedLoop: 2.2 GB at T = 3, an
                 # uncapped T = 20 run reached 21 GB)
                 cora={"alg": "standard", "timeStep": mdl.T / 2000, "taylorTerms": 10,
                       "zonotopeOrder": 20} if not mdl.params
                 else {"alg": "linParamSys-const", "timeStep": mdl.T / 500, "zonotopeOrder": 10,
                       "taylorTerms": 4},
                 jr={"alg": "LGG09", "delta": mdl.T / 2000} if not mdl.params
                 else {"alg": "interval-matrix", "delta": mdl.T / 2000},
                 dynacert={"certified": info["certified"], "theorem": info["theorem"]},
                 source="DynaCert 1")


def all_benches(include_dc1: bool = True) -> list[Bench]:
    out = [building(False), building(True), iss(), heat01(), plan01()]
    if include_dc1:
        out += [dc1(n) for n in DC1_MODELS]
    return out


def bench_json(b: Bench) -> dict:
    """What the CORA and JuliaReach drivers read."""
    m = b.model
    return {"name": b.name, "n": m.n, "A": m.A.tolist(), "B": m.B.tolist(),
            "m": m.B.shape[1], "C": m.C[[b.output]].tolist(),
            "c": (m.c if m.c is not None else np.zeros(m.n)).tolist(),
            "x0_lo": m.x0_lo.tolist(), "x0_hi": m.x0_hi.tolist(),
            "u_lo": m.u_lo.tolist(), "u_hi": m.u_hi.tolist(),
            "params": [{"name": p, "lo": lo, "hi": hi, "A": Ai.tolist()} for p, lo, hi, Ai in m.params],
            "time_varying_params": m.time_varying_params,
            "T": m.T, "quantity": b.quantity, "cora": b.cora, "jr": b.jr}


def write_json(b: Bench, path: Path):
    path.write_text(json.dumps(bench_json(b)))
