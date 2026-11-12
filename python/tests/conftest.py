"""Make `import dynacert` load this checkout, not an installed DynaCert 1."""

import sys
from pathlib import Path

_PY = str(Path(__file__).resolve().parents[1])
if sys.path[:1] != [_PY]:
    sys.path.insert(0, _PY)
for _m in [m for m in sys.modules if m == "dynacert" or m.startswith("dynacert.")]:
    del sys.modules[_m]
