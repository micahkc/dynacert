"""Plots for the kernel-check scaling benchmark: scaling.png / scaling.pdf from results.json.

Four panels, each one measure on one axis (log scales):
  (a) chain family: search, emit and kernel time against state dimension n;
  (b) ring of 6 (n = 12): search and kernel time against vertex count 2^k;
  (c) symmetric ring (N carts, all frictions uncertain, 2^N vertices): kernel and search time
      with and without symmetry reduction;
  (d) size of what the kernel checks: Cert.lean bytes and witness denominator digits
      against n (chain family).
Failed / over-limit cases are drawn as hollow markers at the limit and labelled.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

# categorical slots 1-4 (validated reference palette, light mode)
C1, C2, C3, C4 = "#2a78d6", "#eb6834", "#1baf7a", "#eda100"
INK, MUTED, GRID = "#1f1f1e", "#6b6a63", "#e4e3dd"


def _style(ax, title, xlabel, ylabel):
    ax.set_title(title, loc="left", fontsize=10, color=INK)
    ax.set_xlabel(xlabel, fontsize=9, color=MUTED)
    ax.set_ylabel(ylabel, fontsize=9, color=MUTED)
    ax.grid(True, which="major", color=GRID, linewidth=0.6)
    ax.tick_params(labelsize=8, colors=MUTED)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(GRID)


def _series(ax, xs, ys, color, marker, label):
    pts = [(x, y) for x, y in zip(xs, ys) if y is not None and y > 0]
    if not pts:
        return
    x, y = zip(*pts)
    ax.plot(x, y, color=color, marker=marker, markersize=5, linewidth=1.6, label=label)


def _limits(ax, rows, x_key, y_val, seen=None):
    seen = set() if seen is None else seen
    for r in rows:
        if r["status"] != "ok":
            x = r.get(x_key)
            if x is None:
                continue
            ax.plot([x], [y_val(r)], marker="o", markersize=7, markerfacecolor="none",
                    markeredgecolor=INK, linestyle="none")
            if (x, r["status"]) in seen:
                continue
            seen.add((x, r["status"]))
            ax.annotate(r["status"] + " (8 GB)" * (r["status"] == "limit-memory"), (x, y_val(r)), textcoords="offset points", xytext=(4, 4),
                        fontsize=7, color=INK)


def plot(res: dict, stem: Path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    rows = list(res.values())
    by = lambda sw: sorted([r for r in rows if r.get("sweep") == sw],  # noqa: E731
                           key=lambda r: (r.get("n") or 0, r.get("vertices") or 0))
    net = lambda r: r.get("kernel_s")  # noqa: E731  (raw: imports are ~3-5 s, drawn in (a))
    fig, axs = plt.subplots(2, 2, figsize=(10, 7.5))
    fig.patch.set_facecolor("white")

    ax = axs[0, 0]
    ch = by("chain")
    ok = [r for r in ch if r["status"] == "ok"]
    n = [r["n"] for r in ok]
    _series(ax, n, [net(r) for r in ok], C1, "o", "kernel check (lean Cert.lean)")
    _series(ax, n, [r["search_s"] for r in ok], C2, "s", "search (SDP + exact rounding)")
    _series(ax, n, [r["emit_s"] for r in ok], C3, "^", "emit")
    _series(ax, n, [r.get("baseline_s") for r in ok], MUTED, ".", "imports only (baseline)")
    ax.get_lines()[-1].set_linestyle(":")
    _limits(ax, ch, "n", lambda r: r.get("kernel_s") or r.get("search_s") or 1)
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    _style(ax, "(a) chain: time vs state dimension", "state dimension n", "seconds")
    ax.legend(fontsize=8, frameon=False)

    ax = axs[0, 1]
    vs = by("vertices")
    ok = [r for r in vs if r["status"] == "ok"]
    v = [r["vertices"] for r in ok]
    _series(ax, v, [net(r) for r in ok], C1, "o", "kernel check")
    _series(ax, v, [r["search_s"] for r in ok], C2, "s", "search")
    _limits(ax, vs, "vertices", lambda r: r.get("kernel_s") or r.get("search_s") or 1)
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    _style(ax, "(b) ring of 6 (n = 12): time vs vertices", "polytope vertices 2^k", "seconds")
    ax.legend(fontsize=8, frameon=False)

    ax = axs[1, 0]
    sy, ns = by("ring-sym"), by("ring-nosym")
    seen = set()
    for rs, col, lab in ((sy, C1, "with symmetry"), (ns, C2, "without symmetry")):
        ok = [r for r in rs if r["status"] == "ok"]
        v = [r["vertices"] for r in ok]
        _series(ax, v, [net(r) for r in ok], col, "o", f"kernel, {lab}")
        _series(ax, v, [r["search_s"] for r in ok], col, "x", f"search, {lab}")
        for ln in ax.get_lines()[-1:]:
            ln.set_linestyle("--")
        _limits(ax, rs, "vertices", lambda r: r.get("kernel_s") or r.get("search_s") or 1, seen)
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    _style(ax, "(c) symmetric ring of N (2^N vertices, n = 2N)", "polytope vertices 2^N",
           "seconds")
    ax.legend(fontsize=8, frameon=False)

    ax = axs[1, 1]
    ok = [r for r in ch if r.get("cert_bytes")]
    n = [r["n"] for r in ok]
    _series(ax, n, [r["cert_bytes"] / 1e3 for r in ok], C1, "o", "Cert.lean size (kB)")
    _series(ax, n, [r.get("witness_den_digits_max") for r in ok], C4, "D",
            "largest witness denominator (digits)")
    ax.axhline(4300, color=MUTED, linewidth=0.8, linestyle=":")
    ax.annotate("Python int->str limit (4300 digits)", (min(n or [1]), 4300),
                textcoords="offset points", xytext=(2, 3), fontsize=7, color=MUTED)
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    _style(ax, "(d) chain: size of what the kernel checks", "state dimension n", "kB / digits")
    ax.legend(fontsize=8, frameon=False, loc="lower right")

    fig.suptitle("DynaCert 1 lmi: search and kernel-check time against size", x=0.01,
                 ha="left", fontsize=11, color=INK)
    fig.tight_layout()
    for ext in ("png", "pdf"):
        fig.savefig(f"{stem}.{ext}", dpi=150)
    plt.close(fig)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    data = json.loads((here / "results.json").read_text())
    plot({r["case"]: r for r in data["cases"]}, here / "scaling")
    sys.exit(0)
