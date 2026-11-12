"""Remove `__Dynacert(...)` annotation elements from Modelica source, touching nothing else.

The scan skips comments and string literals, so a comment that mentions `__Dynacert(` stays.
An `annotation(...)` left empty is removed together with the whitespace before it (so
`Real e "Error" annotation(__Dynacert(certify));` becomes `Real e "Error";`); other elements of
the annotation (`experiment(...)`, `Documentation(...)`) are kept verbatim.
"""

from __future__ import annotations

import re

_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def _skip(src: str, i: int) -> int:
    """If a comment or string starts at i, the index after it; else i."""
    if src.startswith("//", i):
        j = src.find("\n", i)
        return len(src) if j < 0 else j
    if src.startswith("/*", i):
        j = src.find("*/", i + 2)
        return len(src) if j < 0 else j + 2
    if src[i] == '"':
        j = i + 1
        while j < len(src):
            if src[j] == "\\":
                j += 2
                continue
            if src[j] == '"':
                return j + 1
            j += 1
        return len(src)
    return i


def _match_paren(src: str, i: int) -> int:
    """`src[i] == '('`; the index of the matching ')'."""
    depth = 0
    j = i
    while j < len(src):
        k = _skip(src, j)
        if k != j:
            j = k
            continue
        c = src[j]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                return j
        j += 1
    raise ValueError("unbalanced parentheses in annotation")


def _split_top(body: str) -> list[tuple[int, int]]:
    """Spans of the top-level comma-separated elements of `body`."""
    spans, depth, start, j = [], 0, 0, 0
    while j < len(body):
        k = _skip(body, j)
        if k != j:
            j = k
            continue
        c = body[j]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "," and depth == 0:
            spans.append((start, j))
            start = j + 1
        j += 1
    spans.append((start, len(body)))
    return [s for s in spans if body[s[0]:s[1]].strip()]


def _is_vendor(elem: str) -> bool:
    m = _IDENT.match(elem.strip())
    return bool(m) and m.group(0).lower() == "__dynacert"


def strip_dynacert(src: str) -> tuple[str, int]:
    """`src` without `__Dynacert` annotation elements, and how many were removed."""
    out, i, last, removed = [], 0, 0, 0
    n = len(src)
    while i < n:
        k = _skip(src, i)
        if k != i:
            i = k
            continue
        m = _IDENT.match(src, i)
        if not m:
            i += 1
            continue
        word = m.group(0)
        if word != "annotation" or (i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_.")):
            i = m.end()
            continue
        j = m.end()
        while j < n and src[j].isspace():
            j += 1
        if j >= n or src[j] != "(":
            i = m.end()
            continue
        close = _match_paren(src, j)
        body = src[j + 1:close]
        spans = _split_top(body)
        keep = [body[a:b] for a, b in spans if not _is_vendor(body[a:b])]
        dropped = len(spans) - len(keep)
        if dropped == 0:
            i = close + 1
            continue
        removed += dropped
        if keep:
            new = "annotation(" + ", ".join(e.strip() for e in keep) + ")"
            out.append(src[last:i])
            out.append(new)
        else:
            s = i
            while s > last and src[s - 1].isspace():
                s -= 1
            e = close + 1
            # a class-level `annotation(...);` standing alone: drop its `;` too
            standalone = (src[s - 1] == ";" if s > 0 else True) or bool(
                re.search(r"\b(equation|algorithm|public|protected)$", src[:s]))
            if standalone:
                t = e
                while t < n and src[t] in " \t":
                    t += 1
                if t < n and src[t] == ";":
                    e = t + 1
                    # keep the line break structure: remove the whole line
                    s2 = i
                    while s2 > 0 and src[s2 - 1] in " \t":
                        s2 -= 1
                    if s2 == 0 or src[s2 - 1] == "\n":
                        s = s2
                        if e < n and src[e] == "\n":
                            e += 1
            out.append(src[last:s])
            last = i = e
            continue
        last = i = close + 1
    out.append(src[last:])
    return "".join(out), removed
