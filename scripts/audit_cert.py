#!/usr/bin/env python3
"""Audit generated DynaCert certificate files (Cert.lean and friends) by token analysis.

A generated certificate may contain only data definitions (rational matrices, vectors, scalars),
applications of the proved library, and a fixed set of tactics. This script checks that, without
building anything: it strips comments and strings, tokenizes, finds every tactic step, and checks
each one against the tables below. It is a second line of defence next to the kernel and
`#print axioms`: the kernel checks that proofs are correct, the audit checks that the generator
only wires library theorems to data and never ships proof search, escapes or new axioms.

Usage:
    scripts/audit_cert.py [--strict] [--json] PATH...

PATH may be a file or a directory (searched recursively for *.lean). Inside a certificate
directory, `Model.lean` (rumoca's transcription) and `Spec.lean` (generated from the spec model)
get the `forbidden` checks only; every other file gets the full certificate checks.

Exit status: 0 = pass, 1 = an error (forbidden construct, unknown tactic, unregistered simp lemma,
bad shape), 2 = usage. Tactics in the LEGACY tier are reported as warnings; `--strict` makes them
errors. docs/lean.md explains every entry.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

# --------------------------------------------------------------------------------------------
# Policy tables (reviewable; docs/lean.md gives the rationale for each entry)
# --------------------------------------------------------------------------------------------

#: Tokens forbidden anywhere outside comments and strings, in every generated file.
FORBIDDEN_TOKENS: dict[str, str] = {
    "sorry": "unproved goal",
    "admit": "unproved goal",
    "sorryAx": "unproved goal",
    "native_decide": "trusts the compiler (Lean.ofReduceBool axiom)",
    "ofReduceBool": "compiler-trust axiom",
    "ofReduceNat": "compiler-trust axiom",
    "trustCompiler": "compiler-trust axiom",
    "axiom": "new axiom",
    "implemented_by": "replaces code seen by the compiler",
    "extern": "replaces code seen by the compiler",
    "unsafe": "unsafe declaration",
    "partial": "partial def (opaque to the kernel)",
    "opaque": "opaque constant",
    "macro": "defines new syntax",
    "macro_rules": "defines new syntax",
    "syntax": "defines new syntax",
    "elab": "defines a new elaborator",
    "elab_rules": "defines a new elaborator",
    "declare_syntax_cat": "defines new syntax",
    "notation": "defines new syntax",
    "infix": "defines new syntax",
    "infixl": "defines new syntax",
    "infixr": "defines new syntax",
    "prefix": "defines new syntax",
    "postfix": "defines new syntax",
    "run_cmd": "runs arbitrary meta code",
    "run_tac": "runs arbitrary meta code",
    "run_elab": "runs arbitrary meta code",
    "#eval": "runs arbitrary code at elaboration time",
    "#exit": "stops elaboration (the rest of the file is unchecked)",
    "initialize": "runs code at import",
    "builtin_initialize": "runs code at import",
    "csimp": "replaces code seen by the compiler",
    "debug.skipKernelTC": "skips the kernel check",
    "Lean.Elab.Tactic": "meta code",
    "Lean.Meta": "meta code",
}

#: Commands (first token of a top-level command) allowed in certificate files.
ALLOWED_COMMANDS = {
    "import", "set_option", "namespace", "end", "open", "section", "variable",
    "def", "abbrev", "theorem", "lemma", "instance", "example", "noncomputable",
    "private", "protected", "@[", "#print", "#check",
}
#: Extra commands allowed in Model.lean / Spec.lean (rumoca's transcription and the spec).
ALLOWED_COMMANDS_MODEL = ALLOWED_COMMANDS | {"structure", "inductive", "deriving", "attribute"}

#: `set_option` names allowed (prefix match on entries ending in '.'). Resource limits and
#: linters only: none of these changes what the kernel accepts.
ALLOWED_OPTIONS = ("linter.", "maxRecDepth", "maxHeartbeats", "synthInstance.maxHeartbeats",
                   "synthInstance.maxSize", "pp.")

#: Attributes allowed in `@[...]` on certificate declarations.
ALLOWED_ATTRIBUTES = {"simp", "reducible", "irreducible", "inline", "local", "instance"}

#: Imports allowed in certificate files (prefixes).
ALLOWED_IMPORTS = ("Certs.", "Dynacert.", "Rumoca.", "Mathlib", "GNC.")

#: CORE tactics: the spec's list (simp only, linear_combination, ring, norm_num, decide +kernel)
#: plus structural wiring that only applies a given term, names a hypothesis, splits a goal the
#: certificate's shape already determines, or normalizes casts/rings deterministically.
CORE_TACTICS = {
    # spec list
    "simp", "linear_combination", "ring", "norm_num", "decide",
    # applying library theorems and data (the proof term is written out)
    "exact", "exacts", "refine", "refine'", "apply", "show", "change", "rfl", "trivial",
    "constructor", "exact_mod_cast", "use",
    # naming and destructuring
    "intro", "intros", "obtain", "rcases", "have", "set", "let", "specialize",
    # rewriting with named equations (no search)
    "rw", "rwa", "rewrite", "erw", "simp_rw", "dsimp", "unfold", "delta", "subst",
    # deterministic normal forms
    "ring_nf", "push_cast", "norm_cast", "funext", "ext", "beta_reduce",
    # decision procedure for the Fin-index side conditions of match arms (`absurd h (by omega)`)
    "omega",
    # case splits whose cases the generator fixed
    "fin_cases", "split_ifs", "by_cases", "cases", "left", "right", "exfalso",
    # combinators over a fixed list of steps
    "try", "all_goals", "any_goals", "focus", "skip", "next", "case",
}

#: LEGACY tactics: used by DynaCert 1 generated certificates, accepted with a warning. They are
#: kernel-checked like everything else, but involve search (linarith/nlinarith: Positivstellensatz
#: certificate search; simp/simp_all/simpa/field_simp: the global simp set; first: backtracking).
#: DynaCert 2 emitters should not need them; `--strict` rejects them.
LEGACY_TACTICS = {"linarith", "nlinarith", "simp_all", "simpa", "field_simp", "first",
                  "positivity"}

#: `simp` lemma names that bare or `simp only` calls may use, besides names bound or declared in
#: the same file. Built from DynaCert 1's generated certificates; extend deliberately.
REGISTERED_SIMP_LEMMAS = {
    # Matrix / vector notation unfolding
    "Matrix.cons_val_zero", "Matrix.cons_val_one", "Matrix.cons_val_succ", "Matrix.cons_val",
    "Matrix.cons_val'", "Matrix.head_cons", "Matrix.head_fin_const", "Matrix.empty_val",
    "Matrix.empty_val'", "Matrix.cons_val_fin_one", "Matrix.smul_apply", "Matrix.add_apply",
    "Matrix.sub_apply", "Matrix.neg_apply", "Matrix.of_apply", "Matrix.mulVec",
    "Matrix.dotProduct", "Matrix.vecHead", "Matrix.vecTail", "Matrix.cons_vec_bit0_eq_alt0",
    "Matrix.fromBlocks_apply₁₁", "Matrix.fromBlocks_apply₁₂", "Matrix.fromBlocks_apply₂₁",
    "Matrix.fromBlocks_apply₂₂", "Matrix.map_apply", "Matrix.transpose_apply",
    "Matrix.cons_val_two", "Matrix.cons_val_three", "Matrix.cons_val_four",
    "mulVec", "dotProduct", "vecHead", "vecTail", "of_apply", "cons_val_zero", "cons_val_one",
    "cons_val_succ", "head_cons", "empty_val", "smul_apply", "fromBlocks",
    # simproc deciding literal `Nat` comparisons (`Sem.get i v` on an in-range index; emit)
    "Nat.reduceLT",
    "Fin.sum_univ_succ", "Fin.sum_univ_zero", "Fin.sum_univ_two", "Fin.sum_univ_three",
    "Fin.sum_univ_four", "Fin.isValue", "Fin.succ_zero_eq_one", "Fin.succ_one_eq_two",
    "Fin.reduceFinMk", "Fin.reduceSucc", "Fin.val_succ", "Fin.coe_ofNat_eq_mod", "Fin.mk_one", "Fin.zero_eta", "Fin.val_zero", "Fin.val_one", "Fin.val_two",
    "Pi.add_apply", "Pi.sub_apply", "Pi.neg_apply", "Pi.smul_apply", "Pi.mul_apply",
    "Function.comp", "Function.comp_apply", "Sum.elim_inl", "Sum.elim_inr",
    "Finset.sum_const", "Finset.card_univ", "Fintype.card_fin", "Finset.sum_sum_type",
    # casts ℚ → ℝ (the kernel checks ℚ facts; these move them to ℝ)
    "Rat.cast_add", "Rat.cast_sub", "Rat.cast_mul", "Rat.cast_neg", "Rat.cast_div",
    "Rat.cast_ofNat", "Rat.cast_one", "Rat.cast_zero", "Rat.cast_inv", "Rat.cast_pow",
    "Rat.cast_natCast", "Rat.cast_intCast", "Rat.coe_castHom", "Rat.cast_id", "Rat.cast_le",
    "Rat.cast_lt", "Rat.cast_sum", "Rat.cast_abs", "Rat.cast_max", "Rat.cast_min",
    "Nat.cast_ofNat", "Int.cast_ofNat", "Int.cast_neg", "Int.cast_one", "Int.cast_zero",
    "RingHom.map_matrix_apply", "RingHom.mapMatrix_apply", "map_add", "map_sub", "map_mul",
    "map_neg", "map_div₀", "map_ofNat", "map_one", "map_zero",
    # ring identities used to clean up the unfolded form
    "one_mul", "mul_one", "zero_mul", "mul_zero", "add_zero", "zero_add", "sub_zero", "zero_sub",
    "neg_mul", "mul_neg", "neg_neg", "neg_zero", "sub_eq_add_neg", "smul_eq_mul", "pow_two",
    "sq", "mul_comm", "mul_assoc", "add_assoc", "add_comm", "div_eq_mul_inv", "one_div",
    "sq_abs", "abs_neg", "abs_mul", "mul_pow", "neg_sq", "inv_inv", "one_pow", "pow_zero",
    "pow_one", "add_sub_cancel", "sub_self", "neg_add_cancel", "add_neg_cancel",
    "ite_true", "ite_false", "if_pos", "if_neg", "and_true", "true_and", "and_self",
    "not_false_eq_true", "eq_self_iff_true", "le_refl", "Nat.ofNat_pos",
    # real-function facts the certificates evaluate at data
    "Real.sqrt_sq", "Real.sq_sqrt", "Real.cos_sq'", "Real.sin_sq", "abs_le", "max_le_iff",
    "le_min_iff", "Set.mem_Icc", "Set.mem_Ico", "Set.mem_Ioo", "Set.mem_setOf_eq",
    "Finset.mem_univ", "Finset.sum_apply",
}
REGISTERED_SIMP_LEMMAS |= {
    "Pi.single_apply", "Pi.zero_apply", "Fintype.sum_sum_type", "Matrix.zero_apply",
    "Matrix.tail_cons", "Matrix.vecMul", "Matrix.mul_apply", "Matrix.cons_val_fin_one",
    "dite_true", "dite_false", "cross_apply", "Nat.one_le_ofNat",
    # Lean core simprocs for numeral arithmetic in Fin/Nat indices
    "Nat.reduceSub", "Nat.reduceMul", "Nat.reduceMod", "Nat.reduceLeDiff", "Nat.reduceAdd",
    # gnc_lean definitions the Lie and funnel certificates unfold
    "GNC.Planning.PolynomialKernel.evaluate", "GNC.PolynomialOrder.value",
}
#: Every declaration of the in-repo proved library (lean/Dynacert, lean/Rumoca) is registered
#: too: unfolding a library definition or rewriting with a library lemma is library application.
LIBRARY_ROOTS = ("Dynacert", "Rumoca")

# --------------------------------------------------------------------------------------------
# Tokenizer
# --------------------------------------------------------------------------------------------


@dataclass
class Tok:
    text: str
    line: int
    col: int
    kind: str  # "id", "num", "sym"
    bol: bool  # first token on its line


_ID_START = re.compile(r"[A-Za-z_À-ɏͰ-Ͽἀ-῿℀-⅏𝒜-𝔷«#@]")
_ID_CHAR = re.compile(r"[A-Za-z0-9_'!?À-ɏͰ-Ͽἀ-῿₀-ₜ"
                      r"ᵢ-ᵪ℀-⅏.₀-₉ᵢⱼₖ]")
_MULTI_SYMS = ("<;>", ":=", "=>", "<|>", "!![", "![", "←", "→", "↔", "≤", "≥", "≠", "<|", "|>",
               "..", "+", "-")


def strip_comments(src: str) -> str:
    """Replace comments and string literals with spaces, keeping line/column positions."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        if depth:
            if src.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif src.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(j, n - 1)
            body = "".join("\n" if ch == "\n" else " " for ch in src[i + 1:j])
            out.append('"' + body + '"')
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def tokenize(src: str) -> list[Tok]:
    toks: list[Tok] = []
    for ln, line in enumerate(strip_comments(src).split("\n"), start=1):
        i, n, first = 0, len(line), True
        while i < n:
            c = line[i]
            if c.isspace():
                i += 1
                continue
            if c == "«":
                j = line.find("»", i)
                j = n if j < 0 else j + 1
                toks.append(Tok(line[i:j], ln, i, "id", first))
            elif _ID_START.match(c) and not (c == "@" and line.startswith("@[", i)):
                j = i + 1
                while j < n and _ID_CHAR.match(line[j]):
                    j += 1
                text = line[i:j].rstrip(".")
                j = i + len(text)
                toks.append(Tok(text, ln, i, "id", first))
            elif c.isdigit():
                j = i + 1
                while j < n and (line[j].isalnum() or line[j] in "._"):
                    j += 1
                toks.append(Tok(line[i:j], ln, i, "num", first))
            else:
                for s in ("@[",) + _MULTI_SYMS:
                    if line.startswith(s, i):
                        j = i + len(s)
                        break
                else:
                    j = i + 1
                toks.append(Tok(line[i:j], ln, i, "sym", first))
            i = j
            first = False
    return toks


# --------------------------------------------------------------------------------------------
# Analysis
# --------------------------------------------------------------------------------------------

OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄", "![": "]", "!![": "]", "@[": "]"}
CLOSE = {")", "]", "}", "⟩", "⦄"}
COMBINATORS = {"try", "all_goals", "any_goals", "focus", "repeat", "iterate", "first"}
SIMP_LIKE = {"simp", "simp_all", "simpa", "dsimp", "field_simp", "simp_rw", "norm_num",
             "push_cast"}
# tactics whose bracket arguments are checked against the simp registry
SIMP_CHECKED = {"simp", "simp_all", "simpa", "dsimp", "field_simp", "norm_num", "push_cast"}


@dataclass
class Finding:
    file: str
    line: int
    severity: str  # "error" | "warning"
    rule: str
    message: str

    def __str__(self) -> str:
        return f"{self.file}:{self.line}: {self.severity}: [{self.rule}] {self.message}"


@dataclass
class Block:
    col: int | None
    depth: int


@dataclass
class FileReport:
    path: str
    profile: str
    findings: list[Finding] = field(default_factory=list)
    tactics: dict[str, int] = field(default_factory=dict)

    @property
    def errors(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == "error"]


def profile_of(path: Path) -> str:
    # Model.lean and Model/Sem.lean are rumoca's transcriptions; Spec.lean is the claim.
    if path.name in ("Model.lean", "Spec.lean") or (path.name == "Sem.lean" and path.parent.name == "Model"):
        return "model"
    return "cert"


def _local_names(toks: list[Tok]) -> set[str]:
    """Names declared or bound in the file (declarations, binders, hypothesis names)."""
    names: set[str] = set()
    binder_kw = {"obtain", "rcases", "intro", "intros", "fun", "set", "have", "let",
                 "by_cases", "rintro"}
    stops = {":", ":=", "=>", "with", ";", "<;>", "|", "←"}
    for i, t in enumerate(toks):
        if t.kind != "id":
            continue
        prev = toks[i - 1].text if i else ""
        if prev in ("def", "theorem", "lemma", "abbrev", "instance", "structure", "have",
                    "set", "let", "with", "at", "case"):
            names.add(t.text)
            names.add(t.text.split(".")[-1])
        if t.text in binder_kw:
            j = i + 1
            while j < len(toks) and toks[j].line == t.line and toks[j].text not in stops:
                if toks[j].kind == "id":
                    names.add(toks[j].text)
                j += 1
        # explicit/implicit binders `(a b : T)` / `{a : T}` / `⦃a⦄` / `∀ a b,`
        if prev in ("(", "{", "⦃", "∀", "∃", "λ"):
            j = i
            while j < len(toks) and toks[j].kind == "id":
                j += 1
            if j < len(toks) and (toks[j].text in (":", ",", "∈") or prev in ("∀", "∃", "λ")):
                names.update(u.text for u in toks[i:j])
    # obtain/rcases patterns that span lines: everything inside ⟨ ⟩ directly after obtain
    for i, t in enumerate(toks):
        if t.text in ("obtain", "rcases") and i + 1 < len(toks):
            depth = 0
            for u in toks[i + 1:i + 400]:
                if depth == 0 and u.text == ":=":
                    break
                if u.text in OPEN:
                    depth += 1
                elif u.text in CLOSE:
                    depth -= 1
                    if depth <= 0:
                        break
                elif u.kind == "id":
                    names.add(u.text)
    return names


def _simp_name_ok(name: str, binders: set[str], decls: set[str]) -> bool:
    if name in REGISTERED_SIMP_LEMMAS or name in binders or name in decls \
            or name in library_names():
        return True
    parts = name.split(".")
    # projections of locals (`hp.1`, `cert.energy`) and qualified certificate declarations
    # (`SectorM0.V`)
    return parts[0] in binders or (len(parts) > 1 and parts[-1] in decls)


DECL_KEYWORDS = ("def", "theorem", "lemma", "abbrev", "instance", "structure", "inductive")


def declared_names(toks: list[Tok]) -> set[str]:
    """Declaration names and structure fields declared in a file (short and qualified)."""
    names: set[str] = set()
    in_structure = False
    for i, t in enumerate(toks):
        if t.bol and t.col == 0:
            in_structure = t.text == "structure"
        if t.text in DECL_KEYWORDS and i + 1 < len(toks) and toks[i + 1].kind == "id":
            n = toks[i + 1].text
            names.update({n, n.split(".")[-1]})
        elif in_structure and t.bol and t.kind == "id" and i + 1 < len(toks) \
                and toks[i + 1].text in (":", "("):
            names.add(t.text)
    return names


_LIBRARY_NAMES: set[str] | None = None


def library_names() -> set[str]:
    """Declaration names (short and namespace-qualified) of lean/Dynacert and lean/Rumoca."""
    global _LIBRARY_NAMES
    if _LIBRARY_NAMES is None:
        lean_dir = Path(__file__).resolve().parent.parent / "lean"
        names: set[str] = set()
        for root in LIBRARY_ROOTS:
            for f in sorted((lean_dir / root).rglob("*.lean")):
                toks = tokenize(f.read_text(encoding="utf-8"))
                names |= declared_names(toks)
                ns: list[str] = []
                for i, t in enumerate(toks):
                    if t.text == "namespace" and i + 1 < len(toks):
                        ns.append(toks[i + 1].text)
                    elif t.text == "end" and t.col == 0 and ns:
                        ns.pop()
                    elif t.text in DECL_KEYWORDS and i + 1 < len(toks) and ns:
                        full = ".".join(ns + [toks[i + 1].text])
                        parts = full.split(".")
                        for k in range(len(parts)):
                            names.add(".".join(parts[k:]))
        _LIBRARY_NAMES = names
    return _LIBRARY_NAMES


def imported_names(path: Path, seen: set[Path] | None = None) -> set[str]:
    """Names declared in the `Certs.*` files this file imports (recursively)."""
    seen = set() if seen is None else seen
    names: set[str] = set()
    # DynaCert 2 standalone projects: `import Spec` (the sibling Spec.lean, `def problem`) and
    # the certificate's own modules (`import CertM0`): sibling files of the same directory
    toks0 = tokenize(path.read_text(encoding="utf-8"))
    for i, t in enumerate(toks0):
        if t.text == "import" and t.col == 0 and i + 1 < len(toks0):
            sib = path.resolve().parent / f"{toks0[i + 1].text}.lean"
            if "." not in toks0[i + 1].text and sib.exists() and sib not in seen:
                seen.add(sib)
                names |= declared_names(tokenize(sib.read_text(encoding="utf-8")))
                names |= imported_names(sib, seen)
    root = next((a for a in path.resolve().parents if a.name == "Certs"), None)
    if root is None:
        return names
    toks = tokenize(path.read_text(encoding="utf-8"))
    for i, t in enumerate(toks):
        if t.text == "import" and t.col == 0 and i + 1 < len(toks):
            mod = toks[i + 1].text
            if not mod.startswith("Certs."):
                continue
            dep = root.joinpath(*mod.split(".")[1:]).with_suffix(".lean")
            if dep.exists() and dep not in seen:
                seen.add(dep)
                names |= declared_names(tokenize(dep.read_text(encoding="utf-8")))
                names |= imported_names(dep, seen)
    return names


#: `--allow-native` (DynaCert 2 `--check native`): the tactic `native_decide` is accepted in
#: certificate files. It trusts Lean's compiler (axiom `Lean.ofReduceBool`), so a certificate
#: audited this way is never reported as kernel-checked. Everything else is unchanged.
ALLOW_NATIVE = False


def audit_tokens(path: str, src: str, profile: str,
                 extra_names: set[str] | None = None) -> FileReport:
    rep = FileReport(path, profile)
    toks = tokenize(src)

    def add(t: Tok, sev: str, rule: str, msg: str) -> None:
        rep.findings.append(Finding(path, t.line, sev, rule, msg))

    # 1. forbidden tokens anywhere
    for t in toks:
        key = t.text
        if key == "native_decide" and ALLOW_NATIVE and profile == "cert":
            continue
        if key in FORBIDDEN_TOKENS:
            add(t, "error", "forbidden", f"`{key}`: {FORBIDDEN_TOKENS[key]}")
        elif "." in key and any(key.endswith("." + f) or key.startswith(f + ".")
                                for f in ("sorry", "native_decide", "sorryAx", "ofReduceBool")):
            add(t, "error", "forbidden", f"`{key}`")
    for i, t in enumerate(toks):
        if t.text == "+" and i + 1 < len(toks) and toks[i + 1].text == "native":
            add(t, "error", "forbidden", "`+native` (decide via the compiler)")
        if t.text == "decide" and i + 1 < len(toks) and toks[i + 1].text == ":=" \
                and i > 0 and toks[i - 1].text == "native":
            add(t, "error", "forbidden", "`native := ...`")

    # 2. top-level commands
    allowed_cmds = ALLOWED_COMMANDS if profile == "cert" else ALLOWED_COMMANDS_MODEL
    for i, t in enumerate(toks):
        if t.col != 0 or not t.bol:
            continue
        if t.text in allowed_cmds or t.text in CLOSE:
            pass
        elif t.text in ("|", "⟨", "(", ")", "fun", "·"):
            pass  # term continuations written at column 0
        else:
            add(t, "error", "command", f"command `{t.text}` is not allowed in a {profile} file")
            continue
        if t.text == "set_option":
            opt = toks[i + 1].text if i + 1 < len(toks) else ""
            if not any(opt == a or (a.endswith(".") and opt.startswith(a))
                       for a in ALLOWED_OPTIONS):
                add(t, "error", "option", f"set_option `{opt}` is not allowed")
        if t.text == "import" and profile == "cert":
            mod = toks[i + 1].text if i + 1 < len(toks) else ""
            if not (mod.startswith(ALLOWED_IMPORTS) or mod in ("Mathlib", "Spec")
                    or re.fullmatch(r"Cert[A-Za-z0-9_]*", mod)):
                add(t, "error", "import", f"import `{mod}` outside the allowed roots")
    # set_option ... in (inside declarations) and attribute contents
    for i, t in enumerate(toks):
        if t.text == "set_option" and not (t.bol and t.col == 0):
            opt = toks[i + 1].text if i + 1 < len(toks) else ""
            if not any(opt == a or (a.endswith(".") and opt.startswith(a))
                       for a in ALLOWED_OPTIONS):
                add(t, "error", "option", f"set_option `{opt}` is not allowed")
        if t.text == "@[" and profile == "cert":
            j = i + 1
            while j < len(toks) and toks[j].text != "]":
                if toks[j].kind == "id" and toks[j].text not in ALLOWED_ATTRIBUTES:
                    add(toks[j], "error", "attribute", f"attribute `{toks[j].text}`")
                j += 1

    if profile != "cert":
        return rep

    # 3. declarations: no `Spec.*` redefinition; `*Cert.lean` must prove `certified : Spec.…`
    for i, t in enumerate(toks):
        if t.text in ("def", "theorem", "lemma", "abbrev", "instance", "structure") \
                and i + 1 < len(toks):
            name = toks[i + 1].text
            if name.startswith("Spec.") or ".Spec." in name or name == "Spec":
                add(t, "error", "shape", f"`{name}`: certificates must not define Spec names")
        if t.text == "namespace" and i + 1 < len(toks):
            ns = toks[i + 1].text
            if ns == "Spec" or ns.endswith(".Spec") or ".Spec." in ns:
                add(t, "error", "shape", f"`namespace {ns}`: certificates must not extend Spec")
    if Path(path).name.endswith("Cert.lean"):
        found = [i for i, t in enumerate(toks) if t.text == "theorem" and i + 3 < len(toks)
                 and toks[i + 1].text == "certified"]
        if len(found) != 1:
            add(toks[0] if toks else Tok("", 1, 0, "sym", True), "error", "shape",
                f"expected exactly one `theorem certified`, found {len(found)}")
        else:
            i = found[0]
            # DynaCert 2: Spec.lean has a top-level `def problem`, so `problem.Claim` (emit)
            if toks[i + 2].text != ":" or not (toks[i + 3].text.startswith("Spec.")
                                                 or toks[i + 3].text == "problem.Claim"):
                add(toks[i], "error", "shape",
                    "`theorem certified` must state a `Spec.*` proposition directly "
                    "(`theorem certified : Spec.Claim …`)")

    # 4. tactic steps
    binders = _local_names(toks)
    decls = declared_names(toks) | (extra_names or set())
    blocks: list[Block] = []
    depth = 0
    expect_head = False
    heads: list[int] = []
    for i, t in enumerate(toks):
        if t.bol:
            if t.col == 0:
                blocks.clear()
                expect_head = False
            else:
                while blocks and blocks[-1].col is not None and t.col < blocks[-1].col:
                    blocks.pop()
                if blocks and blocks[-1].col is None:
                    blocks[-1].col = t.col
                    expect_head = True
                elif blocks and blocks[-1].col == t.col:
                    expect_head = True
        if t.text in CLOSE:
            depth -= 1
            while blocks and blocks[-1].depth > depth:
                blocks.pop()
            expect_head = False
            continue
        if t.text == "," and blocks and blocks[-1].depth == depth:
            blocks.pop()
            expect_head = False
            continue
        if expect_head:
            expect_head = False
            if t.text == "·" or t.text == ".":
                # bullet: the next token heads a nested block at its column
                if i + 1 < len(toks):
                    blocks.append(Block(toks[i + 1].col, depth))
                    expect_head = True
                continue
            if t.text in ("(", "["):  # `(tac; tac)` and `<;> [tac; tac]`
                depth += 1
                blocks.append(Block(None if i + 1 >= len(toks) else toks[i + 1].col, depth))
                expect_head = True
                continue
            if t.text in ("<;>", ";", "|"):
                expect_head = True
                continue
            heads.append(i)
            if t.text in COMBINATORS:
                expect_head = True
            if t.text == "case" or t.text == "next":
                pass  # `case h => tac`: the `=>` below opens the nested step
            if t.text in OPEN:
                depth += 1
            if t.text == "by":
                blocks.append(Block(None, depth))
                expect_head = True
            continue
        if t.text in OPEN:
            depth += 1
            continue
        if t.text == "by":
            nxt = toks[i + 1] if i + 1 < len(toks) else None
            blocks.append(Block(nxt.col if nxt and nxt.line == t.line else None, depth))
            expect_head = nxt is not None and nxt.line == t.line
            continue
        if blocks and t.text in ("<;>", ";"):
            expect_head = True
            continue
        if blocks and t.text == "=>" and heads and toks[heads[-1]].text in ("case", "next"):
            nxt = toks[i + 1] if i + 1 < len(toks) else None
            if nxt is not None and nxt.line == t.line:
                blocks.append(Block(nxt.col, depth))
                expect_head = True
            continue
        if blocks and t.text == "|" and t.bol and heads and toks[heads[-1]].text == "first":
            expect_head = True

    for i in heads:
        t = toks[i]
        name = t.text
        rep.tactics[name] = rep.tactics.get(name, 0) + 1
        if t.kind != "id":
            add(t, "error", "tactic", f"unrecognised tactic step starting with `{name}`")
            continue
        if name in LEGACY_TACTICS:
            add(t, "warning", "legacy-tactic", f"`{name}` (search tactic; DynaCert 1 legacy)")
        elif name not in CORE_TACTICS and not (ALLOW_NATIVE and name == "native_decide"):
            add(t, "error", "tactic", f"tactic `{name}` is not in the allowed list")
            continue
        nxt = toks[i + 1] if i + 1 < len(toks) else None
        if name == "decide":
            if not (nxt and nxt.text == "+" and i + 2 < len(toks)
                    and toks[i + 2].text == "kernel"):
                add(t, "error", "tactic", "`decide` must be `decide +kernel`")
        if name == "simp" and not (nxt and nxt.text == "only"):
            add(t, "warning", "legacy-tactic", "`simp` without `only` (global simp set)")
        if name in SIMP_CHECKED:
            # the lemma list: first `[` on this step before a newline at lower indent
            j = i + 1
            while j < len(toks) and toks[j].line == t.line and toks[j].text not in ("[", "<;>",
                                                                                  ";"):
                j += 1
            if j < len(toks) and toks[j].text == "[" and toks[j].line == t.line:
                d = 0
                for u in toks[j:]:
                    if u.text in OPEN:
                        d += 1
                    elif u.text in CLOSE:
                        d -= 1
                        if d == 0:
                            break
                    elif u.kind == "id" and d == 1 and not _simp_name_ok(u.text, binders, decls):
                        add(u, "error", "simp-lemma",
                            f"`{u.text}` is not a registered simp lemma for `{name}`")
    return rep


def audit_file(path: Path) -> FileReport:
    prof = profile_of(path)
    extra = imported_names(path) if prof == "cert" else set()
    return audit_tokens(str(path), path.read_text(encoding="utf-8"), prof, extra)


def iter_lean(paths: list[str]) -> list[Path]:
    files: list[Path] = []
    for p in map(Path, paths):
        if p.is_dir():
            # backend/ holds copies of intermediate files, not part of the checked project
            files.extend(sorted(q for q in p.rglob("*.lean")
                                if ".lake" not in q.parts and "backend" not in q.relative_to(p).parts))
        elif p.suffix == ".lean":
            files.append(p)
        else:
            raise FileNotFoundError(p)
    return files


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--strict", action="store_true", help="legacy tactics are errors")
    ap.add_argument("--allow-native", action="store_true",
                    help="accept the tactic native_decide in certificate files (dynacert "
                         "--check native; trusts the compiler)")
    ap.add_argument("--json", action="store_true", help="machine-readable report on stdout")
    ap.add_argument("-q", "--quiet", action="store_true", help="print errors only")
    args = ap.parse_args(argv)
    global ALLOW_NATIVE
    ALLOW_NATIVE = args.allow_native
    try:
        files = iter_lean(args.paths)
    except FileNotFoundError as e:
        print(f"audit_cert: no such .lean file or directory: {e}", file=sys.stderr)
        return 2
    reports = [audit_file(f) for f in files]
    if args.strict:
        for r in reports:
            for f in r.findings:
                f.severity = "error"
    n_err = sum(len(r.errors) for r in reports)
    n_warn = sum(len(r.findings) - len(r.errors) for r in reports)
    if args.json:
        json.dump({"files": len(reports), "errors": n_err, "warnings": n_warn,
                   "reports": [{"path": r.path, "profile": r.profile, "tactics": r.tactics,
                                "findings": [f.__dict__ for f in r.findings]}
                               for r in reports]}, sys.stdout, indent=1)
        print()
    else:
        for r in reports:
            for f in r.findings:
                if f.severity == "error" or not args.quiet:
                    print(f)
        legacy = sum(1 for r in reports for f in r.findings if f.rule == "legacy-tactic")
        print(f"audit_cert{' (native_decide allowed)' if ALLOW_NATIVE else ''}: {len(reports)} files, {n_err} errors, {n_warn} warnings"
              f" ({legacy} legacy-tactic uses)")
    return 1 if n_err else 0


if __name__ == "__main__":
    sys.exit(main())
