"""Counterexamples as MA-HS-CSV files (Modelica Association hybrid-signal CSV).

Format (github.com/modelica/MA-HS-CSV, beta for public comment): RFC 4180 CSV with

* a header row of unique column names; the first column is the independent variable (here
  `time`), the others dependent variables;
* commas between columns; a field with a space, comma, double quote or line break is enclosed in
  double quotes, an embedded quote doubled;
* every row the same number of fields; time non-strictly increasing: an event (a discontinuity)
  is two consecutive rows with the same time, the first holding the values before it and the
  second the values after;
* Float64 values as XML Schema `double` (`INF`, `-INF`, `NaN`, decimal or E notation),
  written so they read back bit-identically (`repr`).

A violating run is written with one scalar column per signal: the scenario's input signals
(piecewise constant, with an event row pair at each switch), the plant's states, and the
guarantee's y. Constant scenario coordinates (Interval parameters, boxed start values) are
recorded in a JSON sidecar of the same stem, with the spec, guarantee and horizon, so the file
can be replayed as a test case in the Requirements library's two-run workflow (run 1 is this
file; run 2 replays its inputs into the plant and checks the requirement).
"""

from __future__ import annotations

import csv
import io
import json
import math
from pathlib import Path

import numpy as np

TIME = "time"


def fmt(x: float) -> str:
    x = float(x)
    if math.isnan(x):
        return "NaN"
    if math.isinf(x):
        return "INF" if x > 0 else "-INF"
    return repr(x)


def parse(s: str) -> float:
    s = s.strip()
    if s in ("INF", "+INF"):
        return math.inf
    if s == "-INF":
        return -math.inf
    if s == "NaN":
        return math.nan
    return float(s)


def write(path: Path, columns: dict, time_name: str = TIME) -> Path:
    """`columns` maps name -> array; the time column (with repeated times at events) first."""
    path = Path(path)
    names = [time_name] + [n for n in columns if n != time_name]
    if len(set(names)) != len(names):
        raise ValueError("column names must be unique")
    t = np.asarray(columns[time_name], float)
    if np.any(np.diff(t) < 0):
        raise ValueError("time must be non-strictly increasing")
    cols = [np.asarray(columns[n], float) for n in names]
    if any(len(c) != len(t) for c in cols):
        raise ValueError("every column needs one value per row")
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator="\n", quoting=csv.QUOTE_MINIMAL)
    w.writerow(names)
    for i in range(len(t)):
        w.writerow([fmt(c[i]) for c in cols])
    path.write_text(_fix_quotes(buf.getvalue()))
    return path


def _fix_quotes(text: str) -> str:
    # Python's csv quotes fields with commas, quotes and line breaks; MA-HS-CSV also requires
    # quotes around fields with spaces. Rewrite the header (data fields are numbers).
    head, _, rest = text.partition("\n")
    fields = next(csv.reader([head]))
    out = []
    for f in fields:
        if any(ch in f for ch in ' ,"\r\n'):
            out.append('"' + f.replace('"', '""') + '"')
        else:
            out.append(f)
    return ",".join(out) + "\n" + rest


def read(path: Path) -> dict:
    """Column name -> numpy array, in file order (the first is the independent variable)."""
    with open(path, newline="") as fh:
        rows = list(csv.reader(fh))
    if not rows:
        raise ValueError(f"{path}: empty")
    names = rows[0]
    if len(set(names)) != len(names):
        raise ValueError(f"{path}: duplicate column names")
    data = rows[1:]
    if any(len(r) != len(names) for r in data):
        raise ValueError(f"{path}: rows of different length")
    cols = {n: np.array([parse(r[k]) for r in data], float) for k, n in enumerate(names)}
    t = cols[names[0]]
    if np.any(np.diff(t) < 0):
        raise ValueError(f"{path}: time decreases")
    return cols


def write_run(path: Path, run, space, scenario, ycols: dict, meta: dict) -> Path:
    """Write `run` (a `sim.Run` of `scenario`) as MA-HS-CSV, with each guarantee's y in the
    column `ycols[gid]` (`<guarantee name>.u`, as the report looks for it): the scenario's signals exactly
    (piecewise constant, an event row pair at every switch), other inputs, states and y sampled
    on the run's grid and interpolated linearly at event times (where they are continuous).
    Writes the JSON sidecar next to it."""
    path = Path(path)
    t = np.asarray(run.t, float)
    ev = sorted({float(e) for e in run.events if t[0] < e < t[-1]})
    rows = sorted([(g, 1) for g in set(t.tolist()) - set(ev)] + [(e, 0) for e in ev]
                  + [(e, 1) for e in ev])
    tt = np.array([a for a, _ in rows])
    cols = {TIME: tt}
    chan = {c.name: c for c in space.channels}
    for name, u in run.inputs.items():
        if name in chan:
            f = space.channel_fn(scenario, chan[name])
            # the left limit at an event is the value at the previous row (no switch between)
            cols[name] = np.array([f(a) if b == 1 else f(rows[k - 1][0])
                                   for k, (a, b) in enumerate(rows)])
        else:
            cols[name] = np.interp(tt, t, np.asarray(u, float))
    for name, x in run.states.items():
        cols[name] = np.interp(tt, t, np.asarray(x, float))
    for gid, name in ycols.items():
        if name in cols:
            raise ValueError(f"column {name!r} is both a model variable and a guarantee output")
        cols[name] = np.interp(tt, t, np.asarray(run.outputs[gid], float))
    write(path, cols)
    side = dict(meta)
    side.update({"format": "MA-HS-CSV", "csv": path.name, "time": TIME,
                 "inputs": list(run.inputs), "states": list(run.states), "outputs": ycols,
                 "parameters": dict(run.theta), "start": dict(run.x0), "events": ev,
                 "scenario": scenario.to_json()})
    path.with_suffix(".json").write_text(json.dumps(side, indent=1, default=str))
    return path


def signals(cols: dict, inputs) -> tuple[dict, list]:
    """Input functions from a file's columns: linear between rows, and right-continuous at an
    event row pair (the second row's value holds from the event on). Exact for piecewise-
    constant signals written by `counterexample`. Returns (name -> f(t), event times)."""
    names = list(cols)
    t = cols[names[0]]
    ev = sorted({float(a) for a, b in zip(t[:-1], t[1:]) if a == b})
    out = {}
    for n in inputs:
        v = cols[n]

        def f(x, v=v):
            i1 = int(np.searchsorted(t, x, side="right"))
            i0 = i1 - 1
            if i0 < 0:
                return float(v[0])
            if i1 >= len(t) or t[i0] == x:
                return float(v[i0])
            w = (x - t[i0]) / (t[i1] - t[i0])
            return float(v[i0] + w * (v[i1] - v[i0]))
        out[n] = f
    return out, ev
