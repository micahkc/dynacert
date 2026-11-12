#!/usr/bin/env bash
# Run a Lean/lake command under the machine-wide Lean lock and a memory cap.
# The machine is shared (30 GB); an uncapped kernel check once OOM-killed the desktop session.
# Usage: scripts/lean-capped.sh [-m 8G] lake build Dynacert
set -euo pipefail
mem=8G
if [[ "${1:-}" == "-m" ]]; then mem=$2; shift 2; fi
# lake starts one Lean process per core; with 22 cores that alone exceeds an 8 GB cap.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lock="${DYNACERT_LEAN_LOCK:-$HOME/.cache/dynacert-lean.lock}"
mkdir -p "$(dirname "$lock")"
# Without a systemd user session (e.g. inside the Docker image) the cap is the container's own
# memory limit (`docker build/run --memory 8g`); the lock and low priority still apply.
if ! command -v systemd-run > /dev/null || ! systemctl --user show-environment > /dev/null 2>&1; then
  echo "lean-capped: no systemd user session; relying on the container memory limit" >&2
  exec flock "$lock" nice -n 10 "$@"
fi
exec flock "$lock" systemd-run --user --scope --quiet -p MemoryMax="$mem" -p MemorySwapMax=0 \
  nice -n 10 "$@"
