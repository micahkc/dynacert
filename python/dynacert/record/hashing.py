"""Hashes of the plant source and the spec source (DynaCert 2.0 spec, "Outputs").

A certificate is stale when the plant hash or the spec hash changes. Both are hashes of
Modelica *class text*, not of whole files, so editing the spec cannot stale the plant even when
both live in one file, and editing an unrelated class in the plant's file stales nothing.

    plant hash = the plant class and every class it uses, found in the search path
    spec hash  = the spec model and every class it uses (its envelope, ...), minus the plant's
                 classes and minus the DynaCert library (identified by its version instead)

"Uses" means a class name in a type position: `extends X`, a component declaration `X x(...)`,
or a short class definition `model M = X`. The search path is the spec file's directory, plus
any extra directories passed in, plus `MODELICAPATH`. Names that resolve nowhere (the Modelica
Standard Library, Buildings, ...) are listed as `external`: they are not hashed, so a change
there does not stale the certificate; the record says so.

This is a lexical scanner, not a Modelica parser. When rumoca's class provenance reaches the
Python export it replaces this (the hashes keep their meaning: class text of the closure).
"""

from __future__ import annotations

import hashlib
import os
import re
from dataclasses import dataclass
from pathlib import Path

LIBRARY = "DynaCert"              # the spec library, versioned rather than hashed
BUILTIN = {"Real", "Integer", "Boolean", "String", "enumeration", "ExternalObject",
           "StateSelect", "AssertionLevel", "Clock"}

_KINDS = r"model|block|class|record|connector|package|function|type|operator"
_PREFIX = r"(?:(?:partial|encapsulated|final|expandable|operator|impure|pure|redeclare|" \
          r"replaceable|inner|outer)\s+)*"
_CLASS = re.compile(rf"(?<![\w.]){_PREFIX}(?:{_KINDS})\s+(?!record\b|function\b)([A-Za-z_]\w*)")
_DECL_WORDS = {"parameter", "constant", "input", "output", "flow", "stream", "discrete",
               "replaceable", "inner", "outer", "final", "redeclare", "each", "protected",
               "public"}
_STMT_TYPE = re.compile(r"^\s*((?:[A-Za-z_]\w*\s+)*?)([A-Za-z_][\w.]*)(?:\s*\[[^\]]*\])?\s+"
                        r"[A-Za-z_]\w*")
_EXTENDS = re.compile(r"\bextends\s+([A-Za-z_][\w.]*)")
_SHORT = re.compile(r"=\s*([A-Za-z_][\w.]*)")


def _blank(text: str) -> str:
    """Comments and string literals replaced by spaces (newlines kept), so offsets match."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
        elif text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
        else:
            i += 1
            continue
        for k in range(i, j):
            if out[k] != "\n":
                out[k] = " "
        i = j
    return "".join(out)


@dataclass(frozen=True)
class ClassDef:
    name: str
    file: Path
    start: int
    end: int
    text: str             # raw source of the definition, comments included
    code: str             # the same with comments and strings blanked

    @property
    def sha256(self) -> str:
        return hashlib.sha256(self.text.replace("\r\n", "\n").encode()).hexdigest()


def classes_in(path: Path) -> list[ClassDef]:
    """Every class defined in a .mo file (nested ones too), in source order."""
    raw = Path(path).read_text(encoding="utf-8", errors="replace")
    code = _blank(raw)
    out = []
    for m in _CLASS.finditer(code):
        name = m.group(1)
        if name in ("end",) or name in _DECL_WORDS:
            continue
        rest = code[m.end():]
        short = re.match(r"\s*=", rest)
        if short:
            semi = code.find(";", m.end())
            end = len(code) if semi < 0 else semi + 1
        else:
            e = re.compile(rf"\bend\s+{re.escape(name)}\s*;").search(code, m.end())
            if e is None:
                continue
            end = e.end()
        out.append(ClassDef(name, Path(path), m.start(), end, raw[m.start():end],
                            code[m.start():end]))
    return out


def used_names(c: ClassDef) -> set[str]:
    """Class names in type positions inside `c` (dotted names kept whole)."""
    names = set(_EXTENDS.findall(c.code))
    header = re.match(rf"[^=;\n]*?\b{re.escape(c.name)}\b\s*=\s*([A-Za-z_][\w.]*)", c.code)
    if header:
        names.add(header.group(1))
    body = c.code[c.code.find(c.name) + len(c.name):]
    for stmt in re.split(r";|\bequation\b|\balgorithm\b", body):
        prev = None
        while prev != stmt:                               # collapse modifiers, innermost first
            prev, stmt = stmt, re.sub(r"\([^()]*\)", "", stmt)
        m = _STMT_TYPE.match(stmt.replace("\n", " "))
        if m:
            words, t = m.group(1).split(), m.group(2)
            if all(w in _DECL_WORDS for w in words) and t not in _DECL_WORDS and t not in (
                    "end", "extends", "import", "connect", "if", "for", "when", "within"):
                names.add(t)
    for kind_short in re.finditer(rf"(?:{_KINDS})\s+\w+\s*{_SHORT.pattern}", body):
        names.add(kind_short.group(1))
    return {n for n in names if n.split(".")[0] not in BUILTIN}


def search_path(spec_file: Path, extra=()) -> list[Path]:
    dirs = [Path(spec_file).resolve().parent, *[Path(d) for d in extra]]
    dirs += [Path(d) for d in os.environ.get("MODELICAPATH", "").split(os.pathsep) if d]
    seen, out = set(), []
    for d in dirs:
        d = d.resolve()
        if d not in seen and d.is_dir():
            seen.add(d)
            out.append(d)
    return out


def index(dirs, first: Path | None = None) -> dict[str, ClassDef]:
    """Simple class name -> definition. `first` (the spec file) wins over the search path;
    a library directory named DynaCert is skipped (versioned, not hashed)."""
    files = [Path(first).resolve()] if first else []
    for d in dirs:
        for f in sorted(d.glob("*.mo")):
            if f.resolve() not in files:
                files.append(f.resolve())
    idx: dict[str, ClassDef] = {}
    for f in files:
        if LIBRARY in f.parts:
            continue
        for c in classes_in(f):
            idx.setdefault(c.name, c)
    return idx


@dataclass
class Closure:
    classes: list[ClassDef]
    external: list[str]
    library: list[str]

    def digest(self, root: Path) -> str:
        h = hashlib.sha256()
        for c in sorted(self.classes, key=lambda c: (_rel(c.file, root), c.name)):
            h.update(f"{_rel(c.file, root)}\0{c.name}\0".encode())
            h.update(c.text.replace("\r\n", "\n").encode())
            h.update(b"\0")
        return h.hexdigest()


def closure(name: str, idx: dict[str, ClassDef], exclude: set[str] = frozenset()) -> Closure:
    seen: dict[str, ClassDef] = {}
    external, library = set(), set()
    todo = [name]
    while todo:
        n = todo.pop()
        head = n.split(".")[0]
        if head == LIBRARY:
            library.add(n)
            continue
        key = n if n in idx else (n.split(".")[-1] if n.split(".")[-1] in idx else
                                  (head if head in idx else None))
        if key is None:
            external.add(n)
            continue
        if key in seen or key in exclude:
            continue
        seen[key] = idx[key]
        todo.extend(used_names(idx[key]))
    return Closure(list(seen.values()), sorted(external), sorted(library))


def _rel(p: Path, root: Path) -> str:
    """`p` relative to `root` (a relative `p` is taken as already relative to it)."""
    if not Path(p).is_absolute():
        return Path(p).as_posix()
    try:
        return Path(p).resolve().relative_to(Path(root).resolve()).as_posix()
    except ValueError:
        return Path(p).resolve().as_posix()


def file_sha256(path) -> str | None:
    p = Path(path)
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None


def source_hashes(spec_file, spec_model: str, plant_class: str, root, extra=()) -> dict:
    """The record's `hashes.plant` and `hashes.spec` entries."""
    spec_file = Path(spec_file)
    idx = index(search_path(spec_file, extra), first=spec_file)

    def entry(cl: Closure, top: str) -> dict:
        found = top in idx
        return {
            "sha256": cl.digest(root) if found else None,
            "classes": sorted({c.name for c in cl.classes}),
            "files": sorted({_rel(c.file, root) for c in cl.classes}),
            "external": cl.external,
            **({} if found else {"error": f"class {top} not found in the search path"}),
        }

    plant = closure(plant_class, idx)
    spec = closure(spec_model, idx, exclude={c.name for c in plant.classes})
    return {"plant": entry(plant, plant_class), "spec": {**entry(spec, spec_model),
                                                          "library": spec.library}}


def last_model(spec_file) -> str | None:
    """The last top-level model in a file (DynaCert 1's default for --model)."""
    cs = [c for c in classes_in(Path(spec_file))]
    top = [c for c in cs if not any(o.start < c.start and c.end <= o.end for o in cs if o is not c)]
    models = [c for c in top if re.match(rf"{_PREFIX}(model|block|class)\b", c.code)]
    return models[-1].name if models else None
