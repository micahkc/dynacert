"""Figures from an output directory only (no recomputation): `dynacert plot` and report.pdf.

Reads `OUT/record.json` and the MA-HS-CSV files `dynacert validate` writes:

    OUT/backend/runs/sample_<k>.csv     Monte Carlo runs (inputs, states, each guarantee's y)
    OUT/backend/runs/worst/<id>.csv     the worst run found per guarantee (any method)
    OUT/backend/falsify/<id>.csv        the falsifier's optimized worst case per guarantee

* `runs`: each guaranteed output vs time: every sampled run as a thin line, the worst run
  highlighted, the limit (red, dashed) and the certified bound (blue; dotted when not built).
* `worst`: per guarantee, the disturbance signals the optimizer found vs time with their
  bounds, and the trajectory they produce vs the limit and the certified bound.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

RED, BLUE, GREY, WORST = "#d62728", "#1f77b4", "#7f7f7f", "#ff7f0e"


def _mpl():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    return plt


def _read(path: Path) -> dict:
    from ..validate import mahscsv
    return mahscsv.read(path)


def _slug(s: str) -> str:
    import re
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", s)


def files(out: Path) -> dict:
    b = Path(out) / "backend"
    return {"samples": sorted((b / "runs").glob("sample_*.csv")),
            "worst": {p.stem: p for p in sorted((b / "runs" / "worst").glob("*.csv"))},
            "falsify": {p.stem: p for p in sorted((b / "falsify").glob("*.csv"))}}


def _ycol(g: dict, cols: dict) -> str | None:
    for c in (f"{g['name']}.u", g["target"], g["name"]):
        if c in cols:
            return c
    return None


def num(s) -> str:
    v = Fraction(s)
    return str(v.numerator) if v.denominator == 1 else f"{float(v):.6g}"


def guarantee_title(g: dict) -> str:
    """`MSD-1: |plant.x| ≤ 1 (Position [m])`."""
    y, L = g["target"], num(g["limit"])
    rel = {"Bound": f"|{y}| ≤ {L}", "Upper": f"{y} ≤ {L}", "Lower": f"{y} ≥ {L}"}[g["kind"]]
    d = g.get("description")
    return f"{g['id']}: {rel}" + (f" ({d})" if d else "")


def axis_label(name: str, desc: str | None) -> str:
    return f"{name}\n{desc}" if desc else name


def method_words(m: str) -> str:
    """How a worst run was found, in plain words."""
    if not m:
        return "worst run"
    if m.startswith("falsify"):
        return "worst case found by optimization (falsify)"
    if m == "montecarlo":
        return "worst Monte Carlo run"
    return m


def input_descriptions(rec: dict) -> dict:
    out = {}
    for a in rec.get("assumptions", []):
        for t_, d in zip(a.get("targets") or [a.get("target")], a.get("descriptions") or []):
            if t_ and d:
                out[t_] = d
    return out


def _legend_below(ax, n: int) -> None:
    ax.legend(fontsize=7, loc="upper center", bbox_to_anchor=(0.5, -0.32), ncol=min(n, 4),
              frameon=False)


def _hlines(ax, g: dict) -> None:
    L = float(Fraction(g["limit"]))
    for k, v in enumerate([L, -L] if g["kind"] == "Bound" else [L]):
        ax.axhline(v, color=RED, lw=1.1, ls="--", label="limit" if k == 0 else None)
    kept = g.get("kept")
    if kept:
        b = float(Fraction(kept["bound"]))
        lab = "certified bound" if kept["built"] else "bound (not built)"
        for k, v in enumerate([b, -b] if g["kind"] == "Bound" else [b]):
            ax.axhline(v, color=BLUE, lw=1.1, ls="-" if kept["built"] else ":",
                       label=lab if k == 0 else None)


def runs_figure(rec: dict, out: Path, path: Path) -> Path | None:
    fs = files(out)
    gs = [g for g in rec["guarantees"]
          if fs["samples"] or _slug(g["id"]) in fs["worst"]]
    if not gs:
        return None
    plt = _mpl()
    fig, axes = plt.subplots(len(gs), 1, figsize=(7, 3.0 * len(gs)), squeeze=False)
    samples = [_read(p) for p in fs["samples"]]
    for ax, g in zip(axes[:, 0], gs):
        first = True
        for cols in samples:
            y = _ycol(g, cols)
            if y is None:
                continue
            ax.plot(cols["time"], cols[y], color=GREY, lw=0.5, alpha=0.5,
                    label=f"Monte Carlo runs ({len(samples)})" if first else None)
            first = False
        w = fs["worst"].get(_slug(g["id"]))
        if w is not None:
            cols = _read(w)
            y = _ycol(g, cols)
            if y is not None:
                meta = _meta(w)
                ax.plot(cols["time"], cols[y], color=WORST, lw=1.8,
                        label=method_words(meta.get("method", "")))
        _hlines(ax, g)
        ax.set_title(guarantee_title(g), fontsize=9, loc="left")
        ax.set_xlabel("time t [s]", fontsize=8)
        ax.set_ylabel(axis_label(g["target"], g.get("description")), fontsize=8)
        ax.tick_params(labelsize=7)
        _legend_below(ax, len(ax.get_legend_handles_labels()[1]))
    fig.tight_layout()
    fig.savefig(path, dpi=150)
    plt.close(fig)
    return path


def _meta(csv: Path) -> dict:
    j = csv.with_suffix(".json")
    try:
        return json.loads(j.read_text()) if j.is_file() else {}
    except ValueError:
        return {}


def disturbance_bounds(rec: dict) -> dict:
    """Input name -> (lo, hi) from the record's assumptions (PeakBounded, VaryingInterval,
    BallBounded per component)."""
    out = {}
    for a in rec.get("assumptions", []):
        k = a.get("kind")
        if k == "PeakBounded":
            for t, b in zip(a["targets"], a["bound"]):
                v = float(Fraction(b))
                out[t] = (-v, v)
        elif k == "VaryingInterval":
            out[a["target"]] = (float(Fraction(a["min"])), float(Fraction(a["max"])))
        elif k == "BallBounded":
            r = float(Fraction(a["radius"]))
            for t in a["targets"]:
                out[t] = (-r, r)
    return out


def worst_figure(rec: dict, out: Path, path: Path) -> Path | None:
    fs = files(out)
    gs = [g for g in rec["guarantees"] if _slug(g["id"]) in fs["falsify"]]
    if not gs:
        return None
    bounds = disturbance_bounds(rec)
    plt = _mpl()
    descs = input_descriptions(rec)
    fig, axes = plt.subplots(len(gs), 2, figsize=(11, 3.2 * len(gs)), squeeze=False)
    for (axd, axy), g in zip(axes, gs):
        f = fs["falsify"][_slug(g["id"])]
        cols, meta = _read(f), _meta(f)
        dist = [n for n in meta.get("inputs", []) if n in bounds and n in cols]
        for n in dist:
            axd.plot(cols["time"], cols[n], lw=1.1, label=n)
        shown = set()
        for n in dist:
            lo, hi = bounds[n]
            for v in (lo, hi):
                if v not in shown:
                    axd.axhline(v, color=RED, lw=0.9, ls="--",
                                label="bound" if not shown else None)
                    shown.add(v)
        axd.set_title(f"{g['id']}: disturbance, " + method_words(meta.get("method",
                      "falsify")), fontsize=9, loc="left")
        axd.set_xlabel("time t [s]", fontsize=8)
        if len(dist) == 1:
            axd.set_ylabel(axis_label(dist[0], descs.get(dist[0])), fontsize=8)
        else:
            axd.set_ylabel("disturbance inputs", fontsize=8)
        axd.tick_params(labelsize=7)
        if dist:
            _legend_below(axd, len(axd.get_legend_handles_labels()[1]))
        y = _ycol(g, cols)
        if y is not None:
            axy.plot(cols["time"], cols[y], color=WORST, lw=1.6,
                     label=f"{g['target']} under this disturbance")
        _hlines(axy, g)
        worst = meta.get("worst")
        axy.set_title(guarantee_title(g) + (f", worst {float(worst):.4g}"
                                             if worst is not None else ""),
                      fontsize=9, loc="left")
        axy.set_xlabel("time t [s]", fontsize=8)
        axy.set_ylabel(axis_label(g["target"], g.get("description")), fontsize=8)
        axy.tick_params(labelsize=7)
        _legend_below(axy, len(axy.get_legend_handles_labels()[1]))
    fig.tight_layout()
    fig.savefig(path, dpi=150)
    plt.close(fig)
    return path


def plot(out: Path, what: str = "both", file: Path | None = None) -> list[Path]:
    """Write the figures; returns the files written (none when there is nothing to plot)."""
    from .. import record
    out = Path(out)
    rec = record.load(record.path_for(out))
    kinds = ["runs", "worst"] if what == "both" else [what]
    written = []
    for k in kinds:
        if file is None:
            p = out / "plots" / f"{k}.png"
        elif len(kinds) == 1:
            p = Path(file)
        else:
            p = Path(file).with_name(f"{Path(file).stem}_{k}{Path(file).suffix or '.png'}")
        p.parent.mkdir(parents=True, exist_ok=True)
        r = (runs_figure if k == "runs" else worst_figure)(rec, out, p)
        if r is not None:
            written.append(r)
    return written
