#!/usr/bin/env bash
# Run from the pinned upstream with: lake env bash /path/to/script /path/to/objects
set -eu
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
base=$(cd -- "$1" && pwd)
export LEAN_PATH="$base:$LEAN_PATH"
export LEAN_NUM_THREADS=1
cp "$root/verification/ExactAudit.lean" "$base/ExactAudit.lean"
cd "$base"
lean -o ExactAudit.olean ExactAudit.lean
