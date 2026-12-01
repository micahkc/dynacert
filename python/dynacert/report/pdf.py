"""The report as one PDF (D13), rendered from a certificate record alone.

LaTeX (pdflatex) for the text and tables, matplotlib for the figures. Without pdflatex the same
content goes into a plain matplotlib PDF, so a report always comes out.

Simulated runs: any MA-HS-CSV file referenced as a counterexample in the record, and any
`*.csv` under `<record dir>/runs/` (where validators may drop sample runs), is plotted with
the guarantee's limit and kept bound.
"""

from __future__ import annotations

import csv
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

from . import text as T

VERDICT_COLOR = {"proved": "green!45!black", "violated": "red!70!black",
                 "undecided": "orange!80!black", "proved (native)": "teal!70!black",
                 "certified (not kernel-checked)": "blue!60!black"}

CHECK_TEXT = {
    "kernel": "kernel: every fact decided by the Lean kernel (decide +kernel)",
    "native": "native: numeric facts by native_decide, which trusts Lean's compiler "
              "(extra axioms below); not a kernel-only proof",
    "none": "none: no Lean build; the emitter's exact Python re-check of every fact. "
            "Check later with --check kernel or lake build in OUT"}


# ---- figures ---------------------------------------------------------------------------------

def _mpl():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    return plt


def bounds_figure(rec: dict, path: Path) -> Path | None:
    """One row per guarantee: limit, kept bound, other candidates, worst run found."""
    gs = rec["guarantees"]
    if not gs:
        return None
    plt = _mpl()
    fig, axes = plt.subplots(len(gs), 1, figsize=(6.2, 0.4 + 1.0 * len(gs)), squeeze=False)
    for ax, g in zip(axes[:, 0], gs):
        L = float(Fraction(g["limit"]))
        vals = [L] + [float(Fraction(c["bound"])) for c in g["candidates"]]
        ev = g["evidence"]
        if ev and ev["worst"] is not None:
            vals.append(ev["worst"])
        lo, hi = min(vals + [0.0]), max(vals)
        pad = 0.08 * (hi - lo or 1.0)
        ax.axvspan(L if g["kind"] != "Lower" else lo - pad, hi + pad if g["kind"] != "Lower"
                   else L, color="#d62728", alpha=0.10, lw=0)
        ax.axvline(L, color="#d62728", lw=1.6, label="limit")
        span = (hi - lo) or 1.0
        placed = []                       # x positions of labels already drawn, per row
        for c in sorted(g["candidates"], key=lambda c: Fraction(c["bound"])):
            b = float(Fraction(c["bound"]))
            kept = g["kept"] and c["method"] == g["kept"]["method"]
            ax.plot([b], [0], marker="D" if kept else "|", ms=9 if kept else 14,
                    mfc="#1f77b4" if c["built"] else "white", mec="#1f77b4", mew=1.5,
                    ls="none", label=("kept bound" + ("" if c["built"] else " (not built)"))
                    if kept else None)
            # labels of nearby bounds alternate above and below the axis instead of overlapping
            near = [p for p in placed if abs(p[0] - b) < 0.12 * span]
            above = not near or not near[-1][1]
            placed.append((b, above))
            ax.annotate(c["method"], (b, 0), (0, 10 if above else -16),
                        textcoords="offset points", ha="center", fontsize=6.5, color="#1f77b4")
        if ev and ev["worst"] is not None:
            ax.plot([ev["worst"]], [0], marker="x", color="black", ms=8, mew=1.8, ls="none",
                    label="worst run found")
        ax.set_xlim(lo - pad, hi + pad)
        ax.set_yticks([])
        ax.set_ylim(-1, 1)
        from .plots import guarantee_title
        ax.set_title(guarantee_title(g), fontsize=8, loc="left")
        ax.tick_params(labelsize=7)
        for s in ("left", "right", "top"):
            ax.spines[s].set_visible(False)
    handles, labels = {}, []
    for ax in axes[:, 0]:
        for h, l in zip(*ax.get_legend_handles_labels()):
            handles.setdefault(l, h)
    fig.legend(handles.values(), handles.keys(), loc="lower center", ncol=len(handles),
               fontsize=7, frameon=False)
    fig.tight_layout(rect=(0, 0.12 if len(gs) == 1 else 0.06, 1, 1))
    fig.savefig(path)
    plt.close(fig)
    return path


def read_csv(path: Path) -> tuple[list[str], list[list[float]]]:
    """MA-HS-CSV (header row, time first) as column names and columns."""
    with open(path, newline="") as f:
        rows = [r for r in csv.reader(f) if r and not r[0].startswith("#")]
    head = [h.strip().strip('"') for h in rows[0]]
    cols = [[] for _ in head]
    for r in rows[1:]:
        try:
            vals = [float(v) for v in r]
        except ValueError:
            continue
        for c, v in zip(cols, vals):
            c.append(v)
    return head, cols


def runs_figure(rec: dict, record_dir: Path, path: Path) -> Path | None:
    files = sorted((record_dir / "runs").glob("*.csv")) if (record_dir / "runs").is_dir() \
        else []
    cx = [(g, Path(g["evidence"]["counterexample"])) for g in rec["guarantees"]
          if g["evidence"] and g["evidence"].get("counterexample")]
    traces = []
    for g in rec["guarantees"]:
        for f in files:
            traces.append((g, f, False))
    for g, f in cx:
        traces.append((g, f, True))
    traces = [(g, f if f.is_absolute() else (_root(record_dir) / f), x) for g, f, x in traces]
    traces = [t for t in traces if t[1].is_file()]
    if not traces:
        return None
    plt = _mpl()
    gs = [g for g in rec["guarantees"] if any(t[0] is g for t in traces)]
    fig, axes = plt.subplots(len(gs), 1, figsize=(6.2, 2.2 * len(gs)), squeeze=False)
    for ax, g in zip(axes[:, 0], gs):
        for gg, f, is_cx in traces:
            if gg is not g:
                continue
            head, cols = read_csv(f)
            col = next((i for i, h in enumerate(head) if h in (g["name"], g["target"],
                                                               f"{g['name']}.u")), None)
            if col is None or col == 0:
                continue
            ax.plot(cols[0], cols[col], lw=1.4 if is_cx else 0.6,
                    color="#d62728" if is_cx else "#7f7f7f", alpha=1 if is_cx else 0.5,
                    label="counterexample" if is_cx else None)
        L = float(Fraction(g["limit"]))
        for v in ([L, -L] if g["kind"] == "Bound" else [L]):
            ax.axhline(v, color="#d62728", lw=1, ls="--")
        k = g["kept"]
        if k:
            b = float(Fraction(k["bound"]))
            for v in ([b, -b] if g["kind"] == "Bound" else [b]):
                ax.axhline(v, color="#1f77b4", lw=1, ls="-" if k["built"] else ":")
        ax.set_title(f"{g['id']}: simulated {g['name']}(t)", fontsize=8, loc="left")
        ax.tick_params(labelsize=7)
        ax.set_xlabel("t", fontsize=7)
    fig.tight_layout()
    fig.savefig(path)
    plt.close(fig)
    return path


def _root(record_dir: Path) -> Path:
    from ..record.versions import repo_root
    return repo_root(record_dir)


# ---- LaTeX -----------------------------------------------------------------------------------

def _tt(s) -> str:
    return r"\texttt{" + T.latex_escape(str(s)) + "}"


def _e(s) -> str:
    return T.latex_escape(str(s))


def _is_stub(rec) -> bool:
    return any(m["stub"] for m in rec["methods"]) or bool((rec.get("validation") or {})
                                                          .get("stub"))


def _kept_cell(g) -> str:
    k = g["kept"]
    if not k:
        return "none"
    tag = "built" if k["built"] else "not built"
    if k["stub"]:
        tag += ", stub"
    return f"{_e(T.num(k['bound']))} ({_tt(k['method'])}, {tag})"


def _worst_cell(g) -> str:
    ev = g["evidence"]
    if not ev or ev["worst"] is None:
        return "not run"
    s = f"{ev['worst']:.4g}"
    from .plots import method_words
    m = ev.get("method")
    m = "found by optimization (falsify)" if m and m.startswith("falsify") else (
        method_words(m) if m else None)
    bits = [b for b in (m, f"{ev['runs']} runs" if ev.get("runs") else None,
                        "stub" if ev.get("stub") else None) if b]
    return _e(s + (f" ({', '.join(bits)})" if bits else ""))


def _margin_cell(g) -> str:
    m = g["margin"]
    lo = "-\\infty" if m["lo"] is None else f"{m['lo']:+.3g}"
    hi = "+\\infty" if m["hi"] is None else f"{m['hi']:+.3g}"
    s = f"$[{lo},\\ {hi}]$"
    if m["lo"] is None and g.get("unchecked_margin_lo") is not None:
        s += f"\\newline{{\\scriptsize unchecked lower end {g['unchecked_margin_lo']:+.3g}}}"
    return s


def latex(rec: dict, figures: list[tuple[Path, str]], stale: list[str]) -> str:
    sp = rec["spec"]
    L = [r"\documentclass[10pt]{article}",
         r"\usepackage[margin=2.2cm]{geometry}",
         r"\usepackage[T1]{fontenc}\usepackage{lmodern}\usepackage{amsmath}",
         r"\usepackage{booktabs,tabularx,graphicx,xcolor}",
         r"\usepackage[hidelinks]{hyperref}",
         r"\renewcommand{\arraystretch}{1.2}",
         r"\setlength{\parindent}{0pt}\setlength{\parskip}{0.6em}",
         r"\newcolumntype{Y}{>{\raggedright\arraybackslash}X}",
         r"\begin{document}",
         r"{\Large\bfseries DynaCert report: " + _e(sp["model"]) + r"}\par",
         r"{\small Plant " + _tt(sp["plant_class"]) + " (instance " + _tt(sp["plant"]) +
         "), spec " + _tt(sp["source"]) + r". Record of " + _e(rec.get("updated") or
                                                                 rec["created"]) + r".}\par"]
    banners = []
    if _is_stub(rec):
        banners.append(_e("Stub results: produced by stand-in methods or validators to "
                          "exercise the pipeline. The numbers below are not a search result "
                          "and nothing here is a certificate."))
    chk = rec["theorem"].get("check", "kernel")
    if chk != "kernel":
        banners.append(_e("Check mode " + CHECK_TEXT[chk] + ". Verdicts read \u201c"
                          + ("proved (native)" if chk == "native" else
                             "certified (not kernel-checked)") + "\u201d, never \u201cproved\u201d."))
    if not rec["theorem"]["built"]:
        note = rec["theorem"].get("note", "")
        banners.append(_e("No Lean theorem has been built for this spec, so no guarantee can "
                          "be proved yet" + (f" ({note})." if note else ".")))
    if stale:
        banners.append("Stale: " + _e("; ".join(stale)) +
                       ". Run \\texttt{dynacert check} again.")
    for b in banners:
        L.append(r"\fcolorbox{orange!80!black}{orange!8}{\parbox{\dimexpr\linewidth-2\fboxsep"
                 r"-2\fboxrule}{\small " + b + "}}\\par")

    L.append(r"\section*{What is claimed}")
    L.append(T.to_latex(T.assumptions_sentence(rec)))
    L.append(r"\begin{itemize}")
    for g in rec["guarantees"]:
        L.append(r"\item \textbf{" + _e(g["id"]) + "}: " + T.to_latex(T.guarantee(g, rec)))
    L.append(r"\end{itemize}")
    L.append(r"{\small The assumptions are provided by the environment and are not verified. "
             r"The claim quantifies over solutions; it does not assert that one exists "
             r"(existence is checked numerically, outside the claim).}")

    L.append(r"\section*{Verdicts}")
    L.append(r"{\small The margin of a guarantee is $m^\star = (L - \sup|y|)/s$ for a limit $L$"
             r" and tolerance $s$. A built Lean theorem gives the lower end, the worst run "
             r"found gives the upper end. Proved needs lower end $\ge 0$, violated needs upper "
             r"end $< 0$.}\par")
    L.append(r"\begin{tabularx}{\linewidth}{@{}l l Y Y Y@{}}\toprule")
    L.append(r"ID & Verdict & Kept bound & Worst run found & Margin interval\\\midrule")
    for g in rec["guarantees"]:
        col = VERDICT_COLOR[g["verdict"]]
        L.append(f"{_e(g['id'])} & \\textcolor{{{col}}}{{\\textbf{{{g['verdict']}}}}} & "
                 f"{_kept_cell(g)} & {_worst_cell(g)} & {_margin_cell(g)}\\\\")
    L.append(r"\bottomrule\end{tabularx}")

    for f, cap in figures:
        L.append(r"\begin{center}\includegraphics[width=0.92\linewidth]{" + f.name +
                 r"}\\[-0.3em]{\small " + _e(cap) + r"}\end{center}")
    if not any("simulated" in c for _, c in figures):
        L.append(r"{\small No certified set or tube and no simulated runs are in this record "
                 r"yet.}\par")

    L.append(r"\section*{Methods}")
    L.append(r"\begin{tabularx}{\linewidth}{@{}l l r r Y@{}}\toprule")
    L.append(r"Method & Status & Search [s] & Lean build [s] & Reason or note\\\midrule")
    for m in rec["methods"]:
        fmt = lambda x: "--" if x is None else f"{x:.3g}"
        note = m.get("reason") or "; ".join(m.get("notes", []))
        name = _tt(m["name"]) + (" (stub)" if m["stub"] else "")
        L.append(f"{name} & {_e(m['status'])} & {fmt(m['search_seconds'])} & "
                 f"{fmt(m['kernel_seconds'])} & {_e(note)}\\\\")
    if not rec["methods"]:
        L.append(r"\multicolumn{5}{@{}l}{no methods ran}\\")
    L.append(r"\bottomrule\end{tabularx}")
    refused = [m for m in rec["methods"] if m["status"] in ("refused", "error", "no candidate",
                                                            "build failed")]
    if refused:
        L.append(r"\paragraph{Refusals and failures}")
        L.append(r"\begin{itemize}")
        for m in refused:
            L.append(r"\item " + _tt(m["name"]) + f" ({_e(m['status'])}): " +
                     _e(m.get("reason", "")))
        L.append(r"\end{itemize}")

    L.append(r"\section*{Provenance}")
    th = rec["theorem"]
    hs = rec["hashes"]
    v = rec["versions"]
    ax = rec["axioms"]
    rows = [("Theorem", (_tt(th["name"]) + " in " + _tt(th["file"])) if th["built"]
             else "not built"),
            ("Plant hash", _tt((hs["plant"]["sha256"] or "unknown")[:16]) + " over " +
             _e(", ".join(hs["plant"]["files"]) or "nothing")),
            ("Spec hash", _tt((hs["spec"]["sha256"] or "unknown")[:16]) + " over " +
             _e(", ".join(hs["spec"]["files"]) or "nothing")),
            ("Spec.lean", _tt(hs["spec_lean"]["sha256"][:16]) if hs["spec_lean"]["sha256"]
             else "not generated"),
            ("Check", _e(CHECK_TEXT[chk])),
            ("Axioms", (_e(", ".join(ax["list"])) + (
                _e(" (native_decide adds: " + ", ".join(ax["native"]) + ")")
                if ax.get("native") else "")) if ax["audited"] else "not audited"),
            ("Audit", _e(ax.get("audit") or "not run"))]
    ext = sorted(set(hs["plant"]["external"]) | set(hs["spec"]["external"]))
    if ext:
        rows.append(("Not hashed", _e(", ".join(ext))))
    for k in ("dynacert", "library", "rumoca", "lean", "mathlib", "gnc_lean"):
        rows.append((k, _e(v.get(k) or "unknown")))
    L.append(r"{\small\begin{tabularx}{\linewidth}{@{}l Y@{}}\toprule")
    for a, b in rows:
        L.append(f"{_e(a)} & {b}\\\\")
    L.append(r"\bottomrule\end{tabularx}}")
    L.append(r"\end{document}")
    return "\n".join(L) + "\n"


def render(rec: dict, record_dir: Path, out: Path, *, stale: list[str] = (),
           keep_tex: bool = False) -> Path:
    out = Path(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="dynacert-report-") as td:
        td = Path(td)
        figs = []
        f = bounds_figure(rec, td / "bounds.pdf")
        if f:
            figs.append((f, "The red line is the limit; values to its right break the "
                            "guarantee. Blue marks are the bounds the methods found (filled: "
                            "checked by Lean, hollow: not checked). The black cross is the worst "
                            "simulated run."))
        f = runs_figure(rec, Path(record_dir), td / "runs.pdf")
        if f:
            figs.append((f, "Simulated runs (grey), counterexample (red), limit (dashed red), "
                            "kept bound (blue; dotted when not built)."))
        from . import plots          # OUT/backend/{runs,falsify} (dynacert validate -o OUT)
        f = plots.runs_figure(rec, Path(record_dir), td / "mc_runs.png")
        if f:
            figs.append((f, "Simulated runs inside the assumptions (grey), the worst one "
                            "(orange), the limit (red, dashed) and the bound Lean checked "
                            "(blue; dotted when not checked)."))
        f = plots.worst_figure(rec, Path(record_dir), td / "worst_case.png")
        if f:
            figs.append((f, "The worst disturbance an optimizer found within its bounds (left) "
                            "and the trajectory it causes (right), against the limit and the "
                            "checked bound."))
        tex = latex(rec, figs, list(stale))
        (td / "report.tex").write_text(tex)
        if keep_tex:
            shutil.copy(td / "report.tex", out.with_suffix(".tex"))
        if shutil.which("pdflatex"):
            r = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                                "report.tex"], cwd=td, capture_output=True, text=True,
                               timeout=120)
            if r.returncode == 0 and (td / "report.pdf").is_file():
                shutil.copy(td / "report.pdf", out)
                return out
            log = (td / "report.log").read_text(errors="replace") if (
                td / "report.log").is_file() else r.stdout
            err = next((ln for ln in log.splitlines() if ln.startswith("!")), "pdflatex failed")
            raise RuntimeError(f"pdflatex: {err}")
        return _fallback(rec, figs, list(stale), out)


def _fallback(rec: dict, figs, stale, out: Path) -> Path:
    """No LaTeX: the same statements as wrapped text pages in a matplotlib PDF."""
    import textwrap
    plt = _mpl()
    from matplotlib.backends.backend_pdf import PdfPages
    lines = [f"DynaCert report: {rec['spec']['model']}", ""]
    if stale:
        lines += ["STALE: " + "; ".join(stale), ""]
    if not rec["theorem"]["built"]:
        lines += ["No Lean theorem built, so no guarantee can be proved yet "
                  f"({rec['theorem'].get('note', '')}).", ""]
    lines += textwrap.wrap(T.to_text(T.assumptions_sentence(rec)), 95) + [""]
    for g in rec["guarantees"]:
        lines += textwrap.wrap(f"{g['id']}: " + T.to_text(T.guarantee(g, rec)), 95)
        lines.append(f"   verdict {g['verdict']}, margin [{T.fnum(g['margin']['lo'])}, "
                     f"{T.fnum(g['margin']['hi'])}]")
    lines.append("")
    for m in rec["methods"]:
        lines += textwrap.wrap(f"{m['name']}: {m['status']} {m.get('reason', '')}", 95)
    with PdfPages(out) as pdf:
        for i in range(0, len(lines), 60):
            fig = plt.figure(figsize=(8.27, 11.69))
            fig.text(0.06, 0.96, "\n".join(lines[i:i + 60]), va="top", family="monospace",
                     fontsize=8)
            pdf.savefig(fig)
            plt.close(fig)
    return out
