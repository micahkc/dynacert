#!/usr/bin/env python3
"""Fetch the ARCH-COMP AFF benchmark data and the tools, then write models/*.xml.

* CORA (release tarball from github.com/TUMcps/CORA) into tools/CORA; it ships the ARCH
  repeatability scripts and the published SpaceEx files (Building ``build_48.xml``, ISS
  ``iss_270.xml``), copied to models/published/.
* The full-precision matrices are git-LFS objects in the CORA repo (``build.mat``, ``iss.mat``,
  ``heat3D/heat5.mat``); they go to tools/data/ and are converted to SpaceEx with
  ``spaceex.write`` (models/building48.xml, iss270.xml, heat3d125.xml; platoon9.xml from the
  matrices in the ARCH description). The published Building XML rounds A to 5 digits, so the
  .mat is the source here; tests check that the parsed published files agree with it.
* JuliaReach: ``julia --project=tools/jl`` with ReachabilityAnalysis, LazySets, JSON
  (``tools/jl/Project.toml``; ``--julia`` instantiates it).

    /usr/bin/python3 benchmarks/arch/fetch.py [--julia]
"""

from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
import tarfile
import urllib.request
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import spaceex as sx  # noqa: E402

CORA_TAG = "v2026.1.0"
TOOLS = HERE / "tools"
DATA = TOOLS / "data"
MODELS = HERE / "models"
JULIA = Path.home() / ".juliaup" / "bin" / "julia"
LFS = f"https://media.githubusercontent.com/media/TUMcps/CORA/{CORA_TAG}/models/Cora/"


def _get(url: str, dst: Path):
    if dst.exists() and dst.stat().st_size > 1000:
        return
    dst.parent.mkdir(parents=True, exist_ok=True)
    print(f"fetch {url}")
    with urllib.request.urlopen(url, timeout=600) as r, open(dst, "wb") as f:
        shutil.copyfileobj(r, f)


def fetch_cora():
    if (TOOLS / "CORA" / "contDynamics").exists():
        return
    tgz = TOOLS / "cora_dl" / "cora.tar.gz"
    _get(f"https://api.github.com/repos/TUMcps/CORA/tarball/{CORA_TAG}", tgz)
    dst = TOOLS / "CORA"
    dst.mkdir(parents=True, exist_ok=True)
    with tarfile.open(tgz) as t:
        for mem in t.getmembers():
            parts = Path(mem.name).parts[1:]
            if not parts or mem.issym() or mem.islnk() or ".." in parts:
                continue
            mem.name = str(Path(*parts))
            t.extract(mem, dst)


def _dense(x):
    return np.asarray(x.todense() if hasattr(x, "todense") else x, float)


def write_models():
    import scipy.io as sio

    for f in ("build.mat", "iss.mat", "heat3D/heat5.mat"):
        _get(LFS + f, DATA / Path(f).name)
    MODELS.mkdir(exist_ok=True)
    pub = MODELS / "published"
    pub.mkdir(exist_ok=True)
    for f in ("build_48.xml", "iss_270.xml"):
        shutil.copy(TOOLS / "CORA" / "models" / "SpaceEx" / f, pub / f)
    d = sio.loadmat(DATA / "build.mat")
    A, B, C = _dense(d["A"]), _dense(d["B"]), _dense(d["C"])
    sx.write(sx.LinearModel("building48", A, B, C, np.zeros(48), np.zeros(48), [0.8], [1.0],
                            T=20.0), MODELS)
    d = sio.loadmat(DATA / "iss.mat")
    A, B, C = _dense(d["A"]), _dense(d["B"]), _dense(d["C"])
    sx.write(sx.LinearModel("iss270", A, B, C, np.full(270, -1e-4), np.full(270, 1e-4),
                            [0, 0.8, 0.9], [0.1, 1, 1], T=20.0), MODELS)
    d = sio.loadmat(DATA / "heat5.mat")
    A = _dense(d["A"])
    sx.write(sx.LinearModel("heat3d125", A, np.zeros((125, 0)), np.zeros((0, 125)),
                            np.zeros(125), np.zeros(125), T=40.0), MODELS)
    import benchmarks
    sx.write(benchmarks.platoon_model(), MODELS)


def setup_julia():
    subprocess.run([str(JULIA), f"--project={TOOLS / 'jl'}", "-e",
                    "using Pkg; Pkg.instantiate(); Pkg.precompile()"], check=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--julia", action="store_true")
    a = ap.parse_args()
    fetch_cora()
    write_models()
    if a.julia:
        setup_julia()


if __name__ == "__main__":
    main()
