"""Symmetry reduction of polytopic LMI certificates (untrusted search).

A polytopic family `ẋ = A(θ) x + B w` over the vertices `A₀, …, A_{K-1}` is equivariant under
a signed permutation `G` of the states when `G Aᵢ Gᵀ = A_{π(i)}` for a permutation `π` of the
vertices, `G B = B G_w` for a signed permutation `G_w` of the disturbance channels with
`δ_{G_w(j)} = δ_j`, and `G x₀ = x₀`. For a group `H` of such maps:

* restricting `P` to the commutant `{P : G P Gᵀ = P}` and imposing the LMI at one vertex per
  orbit is lossless (Haar averaging of a feasible `P`);
* two representatives whose difference `Δ` satisfies `ΔᵀE + EΔ = 0` for every commutant
  element `E` give the same LMI, so the parameter along `Δ` cancels (a free parameter);
* each vertex LMI is block diagonal in the eigenbasis of a generic symmetric element of the
  algebra spanned by the vertex's stabilizer, and repeated blocks are kept once.

`find` detects the symmetries automatically from the vertex matrices (permutations of
identical components and sign changes), with no annotation. `solve_reduced` solves the reduced
problem. After rounding, `Reduction.project` puts `P` back into the commutant exactly, so the
congruences hold in exact rationals and Lean needs one PSD witness per orbit
(`Dynacert.PSDWitness.ofVertex`, `Dynacert/Linear/Symmetry.lean`). Nothing here is trusted: a
missed symmetry only costs speed, and a wrong one fails the exact check or the Lean build.

`commutant_float` and `free_directions` are the same steps for continuous symmetry groups given
by group elements or Lie-algebra generators (for example `SO(3)` acting on SE_K(3) log
coordinates).
"""

from __future__ import annotations

import itertools
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction

import numpy as np

from ... import exact
from ...exact import Mat

# --- signed permutations ---------------------------------------------------------------------


@dataclass(frozen=True)
class SignedPerm:
    """The map `e_k ↦ sign[k] · e_{perm[k]}`."""

    perm: tuple
    sign: tuple

    @staticmethod
    def identity(n: int) -> "SignedPerm":
        return SignedPerm(tuple(range(n)), (1,) * n)

    def __len__(self):
        return len(self.perm)

    def matrix(self) -> Mat:
        n = len(self.perm)
        S = exact.zeros(n, n)
        for k, (p, s) in enumerate(zip(self.perm, self.sign)):
            S[p][k] = Fraction(s)
        return S

    def compose(self, other: "SignedPerm") -> "SignedPerm":
        """`self ∘ other`; the matrix is `self.matrix() · other.matrix()`."""
        return SignedPerm(tuple(self.perm[p] for p in other.perm),
                          tuple(s * self.sign[p] for p, s in zip(other.perm, other.sign)))

    def inverse(self) -> "SignedPerm":
        n = len(self.perm)
        perm, sign = [0] * n, [1] * n
        for k, (p, s) in enumerate(zip(self.perm, self.sign)):
            perm[p], sign[p] = k, s
        return SignedPerm(tuple(perm), tuple(sign))

    def conj(self, A: Mat) -> Mat:
        """`G A Gᵀ`."""
        n = len(self.perm)
        out = exact.zeros(n, n)
        for a in range(n):
            for b in range(n):
                if A[a][b]:
                    out[self.perm[a]][self.perm[b]] = self.sign[a] * self.sign[b] * A[a][b]
        return out

    def apply(self, v) -> list:
        out = [Fraction(0)] * len(v)
        for k, (p, s) in enumerate(zip(self.perm, self.sign)):
            out[p] = s * v[k]
        return out

    def is_scalar(self) -> bool:
        """`±I`: acts trivially on `P` and on the vertices."""
        return (self.perm == tuple(range(len(self.perm))) and len(set(self.sign)) <= 1)


@dataclass(frozen=True)
class Symmetry:
    """One element of the symmetry group: states `x`, disturbance channels `w`, vertices."""

    x: SignedPerm
    w: SignedPerm
    vertex: tuple

    def compose(self, other: "Symmetry") -> "Symmetry":
        return Symmetry(self.x.compose(other.x), self.w.compose(other.w),
                        tuple(self.vertex[v] for v in other.vertex))

    def describe(self, names=None) -> str:
        names = names or [f"x{k}" for k in range(len(self.x))]
        cyc, seen = [], set()
        for k in range(len(self.x)):
            if k in seen:
                continue
            c, j = [], k
            while j not in seen:
                seen.add(j)
                c.append(j)
                j = self.x.perm[j]
            if len(c) > 1:
                cyc.append("(" + " ".join(names[j] for j in c) + ")")
        flips = [names[k] for k in range(len(self.x))
                 if self.x.perm[k] == k and self.x.sign[k] < 0]
        parts = cyc + ([f"-[{' '.join(flips)}]"] if flips else [])
        return " ".join(parts) if parts else "identity"


@dataclass
class VertexMap:
    """Vertex `i` is obtained from its representative `rep`: `A_rep S = S (Aᵢ - Δ)`,
    `B S_w = S B`, with `S`, `S_w` signed permutations and `ΔᵀP + PΔ = 0` on the commutant."""

    rep: int
    S: SignedPerm
    Sw: SignedPerm
    delta: Mat | None = None

    def congruence(self) -> Mat:
        """`diag(S, S_w)`; the LMI at `i` is `Tᵀ M_rep T`."""
        n, m = len(self.S), len(self.Sw)
        T = exact.zeros(n + m, n + m)
        for k, (p, s) in enumerate(zip(self.S.perm, self.S.sign)):
            T[p][k] = Fraction(s)
        for k, (p, s) in enumerate(zip(self.Sw.perm, self.Sw.sign)):
            T[n + p][n + k] = Fraction(s)
        return T


@dataclass
class Reduction:
    n: int
    m: int
    generators: list               # nontrivial `Symmetry` generators
    pair_orbits: list              # [(sign, [(a, b, sign)])]: commutant basis, P[a][b] entries
    channel_orbits: list           # lists of channel indices with equal γ
    maps: list                     # per vertex: None (representative) or VertexMap
    free: list = field(default_factory=list)   # (rep kept, rep merged) by a free direction
    group: list | None = None      # all elements, when small enough to enumerate
    _blocks: dict = field(default_factory=dict)

    @property
    def reps(self) -> list:
        return [i for i, mp in enumerate(self.maps) if mp is None]

    @property
    def unknowns(self) -> int:
        return len(self.pair_orbits)

    def trivial(self) -> bool:
        return not self.generators and not self.free

    def basis(self) -> list:
        """Commutant basis: one symmetric matrix per orbit of index pairs."""
        out = []
        for orb in self.pair_orbits:
            E = exact.zeros(self.n, self.n)
            for a, b, s in orb:
                E[a][b] = E[b][a] = Fraction(s)
            out.append(E)
        return out

    def project(self, P: Mat) -> Mat:
        """Exact orthogonal projection onto the commutant (the group average of `G P Gᵀ`)."""
        out = exact.zeros(self.n, self.n)
        for orb in self.pair_orbits:
            avg = sum((s * Fraction(P[a][b]) for a, b, s in orb), Fraction(0)) / len(orb)
            for a, b, s in orb:
                out[a][b] = out[b][a] = s * avg
        return out

    def invariant_gammas(self, gammas) -> list:
        g = list(gammas)
        for orb in self.channel_orbits:
            top = max(g[j] for j in orb)
            for j in orb:
                g[j] = top
        return g

    def describe(self, names=None, vertices: int | None = None) -> str:
        K = len(self.maps)
        full = self.n * (self.n + 1) // 2
        gens = "; ".join(g.describe(names) for g in self.generators) or "none"
        order = f", order {len(self.group)}" if self.group is not None else ""
        lines = [f"symmetry group{order}: generators {gens}",
                 f"P unknowns {full} → {self.unknowns}; vertex LMIs {K} → {len(self.reps)}"]
        if self.free:
            lines.append(f"free directions: {len(self.free)} representative(s) merged "
                         "(the parameter cancels from the LMI)")
        return "\n".join(lines)

    # -- block splitting (Proposition 4) ------------------------------------------------------

    def stabilizer(self, r: int) -> list:
        if self.group is not None:
            return [h for h in self.group if h.vertex[r] == r]
        return [g for g in self.generators if g.vertex[r] == r]

    def blocks(self, r: int, A: Mat, B: Mat, alpha: float, seed: int = 0) -> list:
        """Orthonormal bases `Q_k` with the vertex LMI at `r` block diagonal in them (one copy
        of each repeated block). One full block when the stabilizer is trivial."""
        key = (r, float(alpha))
        if key in self._blocks:
            return self._blocks[key]
        n, m = self.n, self.m
        stab = [h for h in self.stabilizer(r)
                if not (h.x.is_scalar() and h.w.is_scalar())]
        if not stab:
            Qs = [np.eye(n + m)]
            self._blocks[key] = Qs
            return Qs
        rng = np.random.default_rng(seed)

        def sig(h):
            return np.array(VertexMap(r, h.x, h.w).congruence(), dtype=float)

        mats = [sig(h) for h in stab]
        if self.group is None:          # generators only: add words of length two
            mats += [a @ b for a, b in itertools.product(mats, repeat=2)]
        T = sum(rng.standard_normal() * (X + X.T) for X in mats)
        ev, V = np.linalg.eigh(T)
        tol = 1e-8 * max(1.0, np.abs(ev).max())
        groups, cur = [], [0]
        for k in range(1, len(ev)):
            if ev[k] - ev[cur[-1]] <= tol:
                cur.append(k)
            else:
                groups.append(cur)
                cur = [k]
        groups.append(cur)
        Qs = [V[:, g] for g in groups]
        # drop blocks with the same restricted pencil (identical constraints)
        Af, Bf = np.array(A, dtype=float), np.array(B, dtype=float)
        basis = [np.array(E, dtype=float) for E in self.basis()]
        probes = []
        for _ in range(2):
            Pp = sum(rng.standard_normal() * E for E in basis)
            gp = np.zeros(m)
            for orb in self.channel_orbits:
                gp[orb] = rng.standard_normal()
            M = np.block([[Af.T @ Pp + Pp @ Af + alpha * Pp, Pp @ Bf], [Bf.T @ Pp, -np.diag(gp)]])
            probes.append(M)
        kept, prints = [], []
        for Q in Qs:
            fp = np.concatenate([np.sort(np.linalg.eigvalsh(Q.T @ M @ Q)) for M in probes])
            if any(len(fp) == len(f) and np.allclose(fp, f, atol=1e-7 * (1 + np.abs(f).max()))
                   for f in prints):
                continue
            kept.append(Q)
            prints.append(fp)
        self._blocks[key] = kept
        return kept


# --- detection -------------------------------------------------------------------------------


def _colors(As, B, deltas, x0):
    n, m = len(As[0]), len(B[0])
    c = [(tuple(sorted(A[a][a] for A in As)),
          tuple(sorted((abs(B[a][j]), deltas[j]) for j in range(m))),
          abs(x0[a])) for a in range(n)]
    c = _relabel(c)
    for _ in range(n):
        new = []
        for a in range(n):
            nb = sorted((c[b], tuple(sorted(abs(A[a][b]) for A in As)),
                         tuple(sorted(abs(A[b][a]) for A in As)))
                        for b in range(n) if b != a and any(A[a][b] or A[b][a] for A in As))
            new.append((c[a], tuple(nb)))
        new = _relabel(new)
        if len(set(new)) == len(set(c)):
            return new
        c = new
    return c


def _relabel(keys):
    order = {k: i for i, k in enumerate(sorted(set(keys), key=repr))}
    return [order[k] for k in keys]


class _Search:
    def __init__(self, As, B, deltas, x0, node_limit):
        self.As, self.B, self.deltas, self.x0 = As, B, deltas, x0
        self.n, self.m, self.K = len(As[0]), len(B[0]), len(As)
        self.vkey = {}
        for i, A in enumerate(As):
            self.vkey.setdefault(tuple(map(tuple, A)), []).append(i)
        self.colors = _colors(As, B, deltas, x0)
        self.node_limit = node_limit
        self.nodes = 0
        self.exhausted = False

    def complete(self, perm, sign):
        """The full group element for a state map, or None if it is not a symmetry."""
        G = SignedPerm(tuple(perm), tuple(sign))
        if G.apply(self.x0) != list(self.x0):
            return None
        vert, free = [], {k: list(v) for k, v in self.vkey.items()}
        for A in self.As:
            js = free.get(tuple(map(tuple, G.conj(A))))
            if not js:
                return None
            vert.append(js.pop(0))
        cols = [[self.B[a][j] for a in range(self.n)] for j in range(self.m)]
        gcols = [G.apply(c) for c in cols]
        wperm, wsign, used = [None] * self.m, [1] * self.m, set()
        for j in range(self.m):
            for k in range(self.m):
                if k in used or self.deltas[k] != self.deltas[j]:
                    continue
                if cols[k] == gcols[j]:
                    wperm[j], wsign[j] = k, 1
                elif cols[k] == [-v for v in gcols[j]]:
                    wperm[j], wsign[j] = k, -1
                else:
                    continue
                used.add(k)
                break
            if wperm[j] is None:
                return None
        return Symmetry(G, SignedPerm(tuple(wperm), tuple(wsign)), tuple(vert))

    def extend(self, fixed, a, target):
        """A symmetry fixing every point of `fixed` (sign +) and mapping `a ↦ target`."""
        order = list(fixed) + [a] + [k for k in range(self.n) if k not in fixed and k != a]
        imgs = [(k, 1) for k in fixed] + [target]
        if self.colors[target[0]] != self.colors[a]:
            return None
        dom = [[] for _ in range(self.K)]
        img = [[] for _ in range(self.K)]
        for t in range(len(imgs)):
            if not self._push(order, imgs, t, dom, img):
                return None
        return self._dfs(order, imgs, dom, img)

    def _push(self, order, imgs, t, dom, img):
        """Extend the per-vertex partial keys by point `t`; False if the multisets differ."""
        a, (b, s) = order[t], imgs[t]
        if s * self.x0[a] != self.x0[b]:
            return False
        for i, A in enumerate(self.As):
            row = []
            for u in range(t + 1):
                cu, (du, su) = order[u], imgs[u]
                row.append((s * su * A[a][cu], s * su * A[cu][a]))
            dom[i].append(tuple(row))
        for j, A in enumerate(self.As):
            row = []
            for u in range(t + 1):
                du = imgs[u][0]
                row.append((A[b][du], A[du][b]))
            img[j].append(tuple(row))
        return (Counter(tuple(d) for d in dom) == Counter(tuple(d) for d in img))

    def _pop(self, dom, img):
        for d in dom:
            d.pop()
        for d in img:
            d.pop()

    def _dfs(self, order, imgs, dom, img):
        self.nodes += 1
        if self.nodes > self.node_limit:
            self.exhausted = True
            return None
        t = len(imgs)
        if t == self.n:
            perm, sign = [0] * self.n, [1] * self.n
            for a, (b, s) in zip(order, imgs):
                perm[a], sign[a] = b, s
            return self.complete(perm, sign)
        a = order[t]
        used = {b for b, _ in imgs}
        for b in range(self.n):
            if b in used or self.colors[b] != self.colors[a]:
                continue
            for s in (1, -1):
                imgs.append((b, s))
                if self._push(order, imgs, t, dom, img):
                    g = self._dfs(order, imgs, dom, img)
                    if g is not None:
                        return g
                self._pop(dom, img)
                imgs.pop()
        return None


def _orbit(point, gens):
    seen = {point}
    todo = [point]
    while todo:
        k, s = todo.pop()
        for g in gens:
            q = (g.x.perm[k], s * g.x.sign[k])
            if q not in seen:
                seen.add(q)
                todo.append(q)
    return seen


def _generators(srch: _Search) -> list:
    """Generators of the symmetry group by a base-and-strong-generating-set search: at each
    base point, one element per new image of the point among those fixing the earlier ones."""
    n = srch.n
    order = sorted(range(n), key=lambda k: (Counter(srch.colors)[srch.colors[k]], k))
    gens, fixed = [], []
    for a in order:
        if srch.exhausted:
            break
        stab = [g for g in gens if all(g.x.perm[f] == f and g.x.sign[f] == 1 for f in fixed)]
        orb = _orbit((a, 1), stab)
        for b in order:
            if srch.colors[b] != srch.colors[a]:
                continue
            for s in (1, -1):
                if (b, s) in orb:
                    continue
                g = srch.extend(fixed, a, (b, s))
                if g is not None:
                    gens.append(g)
                    stab.append(g)
                    orb = _orbit((a, 1), stab)
        fixed.append(a)
    return gens


def _closure(gens, limit):
    if not gens:
        return []
    ident = Symmetry(SignedPerm.identity(len(gens[0].x)), SignedPerm.identity(len(gens[0].w)),
                     tuple(range(len(gens[0].vertex))))
    seen = {ident}
    todo = [ident]
    while todo:
        h = todo.pop()
        for g in gens:
            q = g.compose(h)
            if q not in seen:
                if len(seen) >= limit:
                    return None
                seen.add(q)
                todo.append(q)
    return list(seen)


def _pair_orbits(n, gens):
    seen = {}
    orbits = []
    for a in range(n):
        for b in range(a, n):
            if (a, b) in seen:
                continue
            members = {(a, b): 1}
            todo = [(a, b)]
            clash = False
            while todo:
                u, v = todo.pop()
                su = members[(u, v)]
                for g in gens:
                    p, q = g.x.perm[u], g.x.perm[v]
                    s = su * g.x.sign[u] * g.x.sign[v]
                    key = (min(p, q), max(p, q))
                    if key in members:
                        if members[key] != s:
                            clash = True
                    else:
                        members[key] = s
                        todo.append(key)
            for key in members:
                seen[key] = True
            if not clash:
                orbits.append([(u, v, s) for (u, v), s in sorted(members.items())])
    return orbits


def _channel_orbits(m, gens):
    parent = list(range(m))

    def root(j):
        while parent[j] != j:
            parent[j] = parent[parent[j]]
            j = parent[j]
        return j

    for g in gens:
        for j in range(m):
            parent[root(j)] = root(g.w.perm[j])
    groups = {}
    for j in range(m):
        groups.setdefault(root(j), []).append(j)
    return [sorted(v) for v in groups.values()]


def _vertex_maps(K, n, m, gens):
    maps = [None] * K
    seen = [False] * K
    for r in range(K):
        if seen[r]:
            continue
        seen[r] = True
        frame = {r: (SignedPerm.identity(n), SignedPerm.identity(m))}
        todo = [r]
        while todo:
            j = todo.pop()
            S, Sw = frame[j]
            for g in gens:
                k = g.vertex[j]
                if seen[k]:
                    continue
                seen[k] = True
                frame[k] = (S.compose(g.x.inverse()), Sw.compose(g.w.inverse()))
                maps[k] = VertexMap(r, *frame[k])
                todo.append(k)
    return maps


def _skew_on(D: Mat, basis) -> bool:
    Dt = exact.transpose(D)
    return all(exact.add(exact.matmul(Dt, E), exact.matmul(E, D)) == exact.zeros(len(D), len(D))
               for E in basis)


def find(As: list, B: Mat, deltas, x0=None, node_limit: int = 20000,
         group_limit: int = 2048) -> Reduction | None:
    """Detect the signed-permutation symmetries and free directions of a polytopic family.
    Returns None when there is nothing to reduce."""
    As = [exact.to_mat(A) for A in As]
    B = exact.to_mat(B)
    n, m = len(As[0]), len(B[0])
    deltas = [Fraction(d) for d in deltas]
    x0 = [Fraction(v) for v in (x0 or [0] * n)]
    srch = _Search(As, B, deltas, x0, node_limit)
    gens = [g for g in _generators(srch) if not (g.x.is_scalar() and g.w.is_scalar())]
    red = Reduction(n, m, gens, _pair_orbits(n, gens), _channel_orbits(m, gens),
                    _vertex_maps(len(As), n, m, gens), group=_closure(gens, group_limit))
    _merge_free(red, As)
    return None if red.trivial() else red


def _merge_free(red: Reduction, As):
    """Merge representatives whose LMIs coincide on the commutant."""
    basis = red.basis()
    fbasis = np.array([np.array(E, dtype=float) for E in basis])
    reps = red.reps
    for k, r2 in enumerate(reps):
        for r1 in reps[:k]:
            if red.maps[r1] is not None:
                continue
            Df = np.array(As[r2], dtype=float) - np.array(As[r1], dtype=float)
            if np.abs(np.einsum("ji,kjl->kil", Df, fbasis)
                      + np.einsum("kij,jl->kil", fbasis, Df)).max(initial=0.0) > 1e-9:
                continue                     # float prefilter; the exact test follows
            D = exact.sub(As[r2], As[r1])
            if not _skew_on(D, basis):
                continue
            red.free.append((r1, r2))
            ident_n, ident_m = SignedPerm.identity(red.n), SignedPerm.identity(red.m)
            for i, mp in enumerate(red.maps):
                if i == r2:
                    red.maps[i] = VertexMap(r1, ident_n, ident_m, D)
                elif mp is not None and mp.rep == r2:
                    St = mp.S.matrix()
                    Di = exact.matmul(exact.matmul(exact.transpose(St), D), St)
                    red.maps[i] = VertexMap(r1, mp.S, mp.Sw, Di)
            break


def check_map(mp: VertexMap, Ar: Mat, Ai: Mat, B: Mat, P: Mat, gammas) -> bool:
    """The hypotheses of `Dynacert.PSDWitness.ofVertex`, in exact rationals. `S` is a signed
    permutation, so `A_r S = S (Aᵢ - Δ)` is `S (Aᵢ - Δ) Sᵀ = A_r` and `SᵀPS = P` is `SPSᵀ = P`."""
    S, Sw = mp.S, mp.Sw
    Ai = Ai if mp.delta is None else exact.sub(Ai, mp.delta)
    if S.conj(Ai) != [list(r) for r in Ar] or S.conj(P) != [list(r) for r in P]:
        return False
    if mp.delta is not None and not _skew_on(mp.delta, [P]):
        return False
    n = len(P)
    for k, (j, t) in enumerate(zip(Sw.perm, Sw.sign)):
        if gammas[j] != gammas[k]:
            return False
        if S.apply([B[a][k] for a in range(n)]) != [t * B[a][j] for a in range(n)]:
            return False
    return True


def derived_witness(W, mp: VertexMap):
    """`(L T, d)`: the witness `PSDWitness.congr` builds for vertex `i` from its
    representative, with `T = diag(S, S_w)` (a signed permutation of the columns of `L`)."""
    L, d = W
    n = len(mp.S)
    cols = [(p, s) for p, s in zip(mp.S.perm, mp.S.sign)] + \
        [(n + p, s) for p, s in zip(mp.Sw.perm, mp.Sw.sign)]
    return [[s * row[p] for p, s in cols] for row in L], d


# --- reduced SDP -----------------------------------------------------------------------------


def _block_data(red: Reduction, r: int, A: Mat, B: Mat, split: bool):
    """Constant matrices of each block at representative `r`: the block is
    `Σₖ pₖ (Xₖ + α Yₖ) - Σₒ gₒ Zₒ` in the commutant coordinates `p` and channel rates `g`."""
    key = ("data", r, split)
    if key in red._blocks:
        return red._blocks[key]
    n, m = red.n, red.m
    Af, Bf = np.array(A, dtype=float), np.array(B, dtype=float)
    Qs = red.blocks(r, A, B, 1.0) if split else [np.eye(n + m)]
    out = []
    for Q in Qs:
        X, Y, Z = [], [], []
        for E in red.basis():
            E = np.array(E, dtype=float)
            X.append(Q.T @ np.block([[Af.T @ E + E @ Af, E @ Bf],
                                     [Bf.T @ E, np.zeros((m, m))]]) @ Q)
            Y.append(Q.T @ np.block([[E, np.zeros((n, m))],
                                     [np.zeros((m, n)), np.zeros((m, m))]]) @ Q)
        for orb in red.channel_orbits:
            D = np.zeros((n + m, n + m))
            for j in orb:
                D[n + j, n + j] = 1.0
            Z.append(Q.T @ D @ Q)
        out.append((X, Y, Z))
    red._blocks[key] = out
    return out


def solve_reduced(red: Reduction, As, B, alpha, delta2, eps=1e-6, split=True):
    """The polytopic per-channel LMI with `P` in the commutant, one LMI per representative, each
    split into its blocks. Returns `(P, γ)` as floats, or None."""
    import cvxpy as cp

    n, m = red.n, red.m
    basis = [np.array(E, dtype=float) for E in red.basis()]
    p = cp.Variable(len(basis))
    gv = cp.Variable(len(red.channel_orbits))
    cons = [sum(p[k] * E for k, E in enumerate(basis)) >> np.eye(n), gv >= 0]
    for r in red.reps:
        for X, Y, Z in _block_data(red, r, As[r], B, split):
            d = X[0].shape[0]
            Fm = np.column_stack([((X[k] + alpha * Y[k]) + (X[k] + alpha * Y[k]).T).ravel() / 2
                                  for k in range(len(X))])
            Gm = np.column_stack([Zo.ravel() for Zo in Z])
            Mx = cp.reshape(Fm @ p - Gm @ gv, (d, d), order="C")
            cons.append(Mx << -eps * np.eye(d))
    w = np.zeros(len(red.channel_orbits))
    for o, orb in enumerate(red.channel_orbits):
        w[o] = sum(delta2[j] for j in orb)
    prob = cp.Problem(cp.Minimize(w @ gv / alpha), cons)
    solver = cp.CLARABEL if "CLARABEL" in cp.installed_solvers() else cp.SCS
    try:
        prob.solve(solver=solver)
    except Exception:  # noqa: BLE001 - solver failure is just "no candidate"
        return None
    if p.value is None or gv.value is None:
        return None
    Pv = sum(float(p.value[k]) * E for k, E in enumerate(basis))
    g = [0.0] * m
    for o, orb in enumerate(red.channel_orbits):
        for j in orb:
            g[j] = max(float(gv.value[o]), 0.0)
    return Pv, g


# --- continuous groups (floats) --------------------------------------------------------------


def commutant_float(dim: int, group=(), algebra=(), tol=1e-9) -> list:
    """Orthonormal basis of `{P = Pᵀ : P G = G P, P X = X P}` for group elements `G` and
    infinitesimal generators `X` (the null space of `P ↦ [P, ·]` over symmetric matrices)."""
    sym = []
    for a in range(dim):
        for b in range(a, dim):
            E = np.zeros((dim, dim))
            E[a, b] = E[b, a] = 1.0 if a == b else 1 / np.sqrt(2)
            sym.append(E)
    gens = [np.asarray(G, dtype=float) for G in group] + [np.asarray(X, dtype=float)
                                                           for X in algebra]
    if not gens:
        return sym
    L = np.array([np.concatenate([(E @ G - G @ E).ravel() for G in gens]) for E in sym]).T
    _, s, Vt = np.linalg.svd(L)
    rank = int((s > tol * max(1.0, s.max() if len(s) else 1.0)).sum())
    null = Vt[rank:]
    return [sum(c * E for c, E in zip(v, sym)) for v in null]


def free_directions(directions, basis, tol=1e-9) -> list[int]:
    """Indices `j` with `A_jᵀE + E A_j = 0` for every commutant element `E`: the parameter
    along `A_j` cancels from the certificate and may vary without bound."""
    out = []
    for j, Aj in enumerate(directions):
        Aj = np.asarray(Aj, dtype=float)
        if all(np.abs(Aj.T @ E + E @ Aj).max() <= tol * (1 + np.abs(E).max()) for E in basis):
            out.append(j)
    return out


def so3_on_blocks(blocks: int) -> list:
    """Infinitesimal generators of `SO(3)` acting as `I_blocks ⊗ Q` on `(ℝ³)^blocks`."""
    gens = []
    for k in range(3):
        X = np.zeros((3, 3))
        i, j = (k + 1) % 3, (k + 2) % 3
        X[i, j], X[j, i] = -1.0, 1.0
        gens.append(np.kron(np.eye(blocks), X))
    return gens
