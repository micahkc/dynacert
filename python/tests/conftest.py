"""Make `import dynacert` load this checkout, not an installed DynaCert 1."""

import sys
from pathlib import Path

_PY = str(Path(__file__).resolve().parents[1])
if sys.path[:1] != [_PY]:
    sys.path.insert(0, _PY)
for _m in [m for m in sys.modules if m == "dynacert" or m.startswith("dynacert.")]:
    del sys.modules[_m]


# DynaCert 2's rumoca (docs/rumoca-dynacert-v2.md) is found through DYNACERT_RUMOCA_V2 (or
# DYNACERT_RUMOCA, DYNACERT_TARGETS, PYTHONPATH). Without it, a test that compiles Modelica is
# skipped with that reason instead of failing.
import pytest  # noqa: E402


@pytest.hookimpl(hookwrapper=True)
def pytest_runtest_call(item):
    outcome = yield
    exc = outcome.excinfo
    if exc is not None and exc[0].__name__ == "RumocaMissing":
        outcome.force_exception(pytest.skip.Exception(f"needs DynaCert 2's rumoca: {exc[1]}"))
