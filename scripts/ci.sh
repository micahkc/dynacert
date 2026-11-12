#!/usr/bin/env bash
# DynaCert 2 local CI (there is no hosted CI). Run from anywhere:
#
#   scripts/ci.sh                 # every step
#   scripts/ci.sh --skip-lean     # skip the Lean library build and axiom check
#   scripts/ci.sh --skip-certs    # skip rebuilding certs/Certs in Lean (the audit still runs)
#   scripts/ci.sh --skip-rumoca   # skip the rumoca pin check (e.g. no pinned binary present)
#
# Steps: (1) Lean library build + axiom check, (2) audit of every generated certificate file,
# (3) Lean rebuild of every certificate, (4) Python tests, (5) rumoca version/prelude check.
# Every lake/lean call goes through scripts/lean-capped.sh (machine-wide lock, memory cap).
# Pins are documented in docs/reproducibility.md; update both together.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CAPPED="$ROOT/scripts/lean-capped.sh"
PY="${DYNACERT_PYTHON:-/usr/bin/python3}"
# Parallel Lean processes inside one lake build. Each Mathlib-importing process is ~1-2 GB
# resident, so 3 fits the 8 GB cap; lake's default (one per core) gets OOM-killed.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
LEAN_MEM="${DYNACERT_LEAN_MEM:-8G}"

# ---- rumoca pins ------------------------------------------------------------------------
# Lean-target rumoca (DynaCert's lean-dae templates need it; upstream 0.10.3 rejects them).
RUMOCA_LEAN="${DYNACERT_RUMOCA:-$ROOT/../rumoca/lean_target/rumoca-dynacert-pinned}"
RUMOCA_LEAN_VERSION="rumoca 0.10.1"
RUMOCA_LEAN_SHA256="0f447043e00aebc42ebbaf59e84019d800ea3d11737ae49b3ab2f79968752e30"
# lean-dae template directory rumoca renders Model.lean and Rumoca/Prelude.lean from.
RUMOCA_TARGETS="${DYNACERT_TARGETS:-$ROOT/../rumoca/rumoca-dynacert/examples/codegen}"
# General-purpose rumoca CLI (simulation, other targets) and the Python binding.
RUMOCA_CLI="${DYNACERT_RUMOCA_CLI:-$HOME/.cargo/bin/rumoca}"
RUMOCA_CLI_VERSION="rumoca 0.10.3"
RUMOCA_PY_VERSION="0.10.3"

skip_lean=0 skip_certs=0 skip_rumoca=0
for a in "$@"; do
  case "$a" in
    --skip-lean) skip_lean=1 ;;
    --skip-certs) skip_certs=1 ;;
    --skip-rumoca) skip_rumoca=1 ;;
    -h|--help) sed -n '2,12p' "$0"; exit 0 ;;
    *) echo "ci.sh: unknown option $a" >&2; exit 2 ;;
  esac
done

failed=()
step() { printf '\n==== %s ====\n' "$*"; }
fail() { echo "FAIL: $*"; failed+=("$*"); }
t0=$SECONDS

# ---- 1. Lean library ----------------------------------------------------------------------
if (( ! skip_lean )); then
  step "Lean library build (cap $LEAN_MEM, $LEAN_NUM_THREADS threads)"
  free -g | sed -n '1,2p'
  cd "$ROOT/lean"
  ts=$SECONDS
  if "$CAPPED" -m "$LEAN_MEM" lake build Dynacert Rumoca; then
    echo "library built in $((SECONDS - ts)) s"
  else
    fail "lake build Dynacert Rumoca"
  fi

  step "Trust policy: sources"
  # Token check of the library sources (comments and strings stripped by audit_cert's tokenizer).
  "$PY" - "$ROOT/lean" <<'PYEOF' || fail "sorry/admit/native_decide/axiom in lean/ sources"
import sys, importlib.util, pathlib
root = pathlib.Path(sys.argv[1])
spec = importlib.util.spec_from_file_location("audit_cert", root.parent / "scripts" / "audit_cert.py")
audit = importlib.util.module_from_spec(spec); sys.modules["audit_cert"] = audit
spec.loader.exec_module(audit)
bad = {"sorry", "admit", "native_decide", "axiom", "sorryAx", "ofReduceBool"}
hits = [f"{f}:{t.line}: {t.text}" for d in ("Dynacert", "Rumoca")
        for f in sorted((root / d).rglob("*.lean"))
        for t in audit.tokenize(f.read_text(encoding="utf-8")) if t.text in bad]
print("\n".join(hits) if hits else "no sorry, admit, native_decide or axiom in lean/Dynacert, lean/Rumoca")
sys.exit(1 if hits else 0)
PYEOF

  step "Trust policy: axioms of every library declaration"
  # AxiomCheck.lean imports Dynacert; add every Rumoca module (Rumoca/Fn grows with models).
  { find Rumoca -name '*.lean' | sort | sed 's|/|.|g; s|\.lean$||; s|^|import |'
    grep -v '^import' AxiomCheck.lean; } > .lake/AxiomCheckAll.lean
  sed -i '1i import Dynacert' .lake/AxiomCheckAll.lean
  if ! "$CAPPED" -m "$LEAN_MEM" lake env lean .lake/AxiomCheckAll.lean; then
    fail "axiom check"
  fi
  cd "$ROOT"
fi

# ---- 2. audit ------------------------------------------------------------------------------
step "Audit of generated certificate files"
if compgen -G "$ROOT/certs/Certs/*/*.lean" > /dev/null; then
  "$PY" "$ROOT/scripts/audit_cert.py" -q "$ROOT/certs" || fail "audit_cert.py certs/"
else
  echo "no certificates under certs/Certs yet"
fi

# ---- 3. certificates in Lean ----------------------------------------------------------------
if (( ! skip_lean && ! skip_certs )) && compgen -G "$ROOT/certs/Certs/*/*.lean" > /dev/null; then
  step "Lean rebuild of every certificate"
  cd "$ROOT/lean"
  # One model directory per lake call keeps peak memory to the largest single certificate.
  for d in "$ROOT"/certs/Certs/*/; do
    m=$(basename "$d")
    mods=()
    for f in "$d"*.lean; do mods+=("Certs.$m.$(basename "$f" .lean)"); done
    "$CAPPED" -m "$LEAN_MEM" lake build "${mods[@]}" > "$ROOT/lean/.lake/cert-$m.log" 2>&1 \
      && echo "ok   $m" || { echo "FAIL $m (lean/.lake/cert-$m.log)"; fail "Lean cert $m"; }
  done
  cd "$ROOT"
fi

# ---- 4. Python tests ----------------------------------------------------------------------
step "Python tests"
( cd "$ROOT" && PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 "$PY" -m pytest python/tests -q \
    -p no:cacheprovider ) || fail "pytest"

# ---- 5. rumoca pins ----------------------------------------------------------------------
if (( ! skip_rumoca )); then
  step "rumoca pins"
  if [[ -x "$RUMOCA_LEAN" ]]; then
    v=$("$RUMOCA_LEAN" --version)
    s=$(sha256sum "$RUMOCA_LEAN" | cut -d' ' -f1)
    echo "lean-target rumoca: $RUMOCA_LEAN ($v, sha256 ${s:0:16})"
    [[ "$v" == "$RUMOCA_LEAN_VERSION" ]] || fail "lean-target rumoca version $v != $RUMOCA_LEAN_VERSION"
    [[ "$s" == "$RUMOCA_LEAN_SHA256" ]] || fail "lean-target rumoca sha256 differs from the pin"
    if [[ -d "$RUMOCA_TARGETS/lean_dae" ]]; then
      tmp=$(mktemp -d)
      printf 'model Tiny\n  Real x(start = 1);\nequation\n  der(x) = -x;\nend Tiny;\n' > "$tmp/Tiny.mo"
      if "$RUMOCA_LEAN" compile "$tmp/Tiny.mo" --model Tiny --target "$RUMOCA_TARGETS/lean_dae" \
          --output "$tmp/out" > "$tmp/log" 2>&1; then
        if cmp -s "$tmp/out/Rumoca/Prelude.lean" "$ROOT/lean/Rumoca/Prelude.lean"; then
          echo "Rumoca/Prelude.lean matches rumoca's output ($(sha256sum "$ROOT/lean/Rumoca/Prelude.lean" | cut -c1-16))"
        else
          fail "rumoca emits a different Rumoca/Prelude.lean than lean/Rumoca/Prelude.lean"
        fi
      else
        cat "$tmp/log"; fail "rumoca lean-dae export of a one-state model"
      fi
      rm -rf "$tmp"
    else
      fail "lean-dae templates not found at $RUMOCA_TARGETS/lean_dae (set DYNACERT_TARGETS)"
    fi
  else
    fail "lean-target rumoca not found at $RUMOCA_LEAN (set DYNACERT_RUMOCA)"
  fi
  if [[ -x "$RUMOCA_CLI" ]]; then
    v=$("$RUMOCA_CLI" --version)
    echo "rumoca CLI: $RUMOCA_CLI ($v)"
    [[ "$v" == "$RUMOCA_CLI_VERSION" ]] || fail "rumoca CLI version $v != $RUMOCA_CLI_VERSION"
  else
    fail "rumoca CLI not found at $RUMOCA_CLI (set DYNACERT_RUMOCA_CLI)"
  fi
  pv=$("$PY" -c 'import importlib.metadata as m; print(m.version("rumoca"))' 2>/dev/null || echo none)
  echo "rumoca Python binding: $pv"
  [[ "$pv" == "$RUMOCA_PY_VERSION" ]] || fail "rumoca Python binding $pv != $RUMOCA_PY_VERSION"
fi

# ---- summary ----------------------------------------------------------------------------
step "Summary ($((SECONDS - t0)) s)"
if (( ${#failed[@]} )); then
  printf 'FAILED: %s\n' "${failed[@]}"
  exit 1
fi
echo "all steps passed"
