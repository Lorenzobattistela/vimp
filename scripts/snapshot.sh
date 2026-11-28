#!/usr/bin/env bash
# Runs the benchmarks and saves
# the result as a snapshot.
#
# Usage: scripts/snapshot.sh [label]
#
# Writes
#   bench/snapshots/<date>_<commit>[_label].json
# with the commit, whether the
# compiler had uncommitted
# changes, and the full bench
# result. Prints the table too.
set -euo pipefail
cd "$(dirname "$0")/.."

label="${1:-}"
mkdir -p bench/snapshots

lake build bench >/dev/null 2>&1 \
  || { lake build bench 2>&1 | tail -30; echo "FAIL: build failed" >&2; exit 1; }

commit=$(git rev-parse --short HEAD)
dirty=false
[ -n "$(git status --porcelain -- Imp)" ] && dirty=true
date=$(date +%Y-%m-%dT%H-%M-%S)

name="${date}_${commit}"
$dirty && name="${name}-dirty"
[ -n "$label" ] && name="${name}_${label}"
out="bench/snapshots/${name}.json"

# The bench exits 1 if any run
# is wrong; keep the snapshot
# anyway, and report it.
status=0
result=$(lake exe bench --json) || status=$?

{
  echo "{"
  echo "  \"commit\": \"$commit\","
  echo "  \"dirty\": $dirty,"
  echo "  \"date\": \"$date\","
  echo "  \"label\": \"$label\","
  echo "  \"result\": $result"
  echo "}"
} > "$out"

lake exe bench || true
echo
echo "saved $out"
[ "$status" -eq 0 ] || { echo "WARNING: some runs were wrong" >&2; exit 1; }
