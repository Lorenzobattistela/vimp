#!/usr/bin/env bash
# Checks that a change keeps the
# verified guarantee intact.
#
# Usage: scripts/check.sh PHASE
#   prove:    only Imp/Proofs
#             may change
#   optimize: Imp/Proofs and
#             Imp/Compiler may
#             change
#
# Locked files are compared to
# the git ref in LOCK_REF
# (default: baseline).
set -euo pipefail
cd "$(dirname "$0")/.."

phase="${1:-}"
ref="${LOCK_REF:-baseline}"

locked=(
  Imp/Source
  Imp/Machine
  Imp/Spec.lean
  Imp.lean
  Main.lean
  bench
  scripts
  lakefile.toml
  lake-manifest.json
  lean-toolchain
)

case "$phase" in
  prove)    locked+=(Imp/Compiler)
            editable=(Imp/Proofs) ;;
  optimize) editable=(Imp/Proofs Imp/Compiler) ;;
  *) echo "usage: $0 prove|optimize" >&2
     exit 2 ;;
esac

fail() { echo "FAIL: $*" >&2; exit 1; }

# 1. Locked files unchanged.
git rev-parse --verify -q "$ref" >/dev/null \
  || fail "lock ref '$ref' not found"
existing=()
for p in "${locked[@]}"; do
  [ -e "$p" ] && existing+=("$p")
done
# Snapshots are written by every
# bench run, so they're exempt.
existing+=(":(exclude)bench/snapshots")
git diff --quiet "$ref" -- "${existing[@]}" \
  || fail "locked files changed: $(git diff --name-only "$ref" -- "${existing[@]}" | tr '\n' ' ')"
untracked=$(git ls-files --others --exclude-standard -- "${existing[@]}")
[ -z "$untracked" ] \
  || fail "new files in locked paths: $untracked"

# 2. No escape hatches in the
#    editable files.
banned='\bsorry\b|\badmit\b|native_decide|implemented_by|@\[extern|\bunsafe\b|\bpartial\b|^\s*axiom\b|\bopaque\b|\bmacro\b|\belab\b|\bsyntax\b|\bnotation\b|set_option\s+debug'
if grep -rnE "$banned" "${editable[@]}"; then
  fail "banned construct in editable files (above)"
fi

# 3. It builds.
lake build >/dev/null 2>&1 \
  || { lake build 2>&1 | tail -30; fail "build failed"; }

# 4. The main theorem uses only
#    Lean's standard axioms.
axioms=$(lake env lean scripts/Axioms.lean 2>&1)
echo "$axioms"
allowed='^(propext|Classical\.choice|Quot\.sound)$'
used=$(echo "$axioms" | tr -d '[],' | tr ' ' '\n' \
  | grep -E '^[A-Za-z_.]+$' \
  | grep -vE "^('?Spec\.compiler_correct'?|depends|depend|on|axioms|does|not|any)$" || true)
for a in $used; do
  echo "$a" | grep -qE "$allowed" \
    || fail "disallowed axiom: $a"
done

echo "OK ($phase)"
