"""Methods behind the contract (`contract.py`), ported from DynaCert 1 one at a time.

Importing this package registers every ported method; `portfolio()` lists them cheapest
first: lmi (10) < polyhedral (20) < switched (30) < sector (40) < compose (45). The search
code is a copy of DynaCert 1's (`methods/search/`), checked against it as the oracle
(`oracle_compare.py`, docs/methods.md). Emitting Lean is not ported yet (`emit` raises
`NotImplementedError`).
"""

from .contract import REGISTRY, YES, Applies, Candidate, Method, portfolio, register
from . import lmi, polyhedral, switched, sector  # noqa: E402,F401  (registration)

__all__ = ["REGISTRY", "YES", "Applies", "Candidate", "Method", "portfolio", "register"]
