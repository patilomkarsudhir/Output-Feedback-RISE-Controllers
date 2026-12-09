#!/usr/bin/env bash
# Checks RiseOFB.lean with core Lean 4 (version pinned in lean-toolchain, no Mathlib).
# Prints PASS only if the file compiles without errors, contains no sorry, no declared axiom,
# and no native_decide, and every printed axiom list is within {propext, Classical.choice, Quot.sound}.
set -uo pipefail
cd "$(dirname "$0")"
command -v lean >/dev/null 2>&1 || { echo "lean not found: install Lean 4 with elan and rerun"; exit 1; }
if grep -nE '^[[:space:]]*axiom[[:space:]]|native_decide|sorry' RiseOFB.lean; then
  echo "FAIL: the source contains sorry, a declared axiom, or native_decide"; exit 2
fi
OUT="$(lean RiseOFB.lean 2>&1)"; RC=$?
echo "$OUT"
lean --version
if [ $RC -ne 0 ] || echo "$OUT" | grep -qiE "error|sorry"; then echo "FAIL: RiseOFB.lean did not check"; exit 1; fi
if echo "$OUT" | grep "depends on axioms" | grep -vqE "\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]"; then
  echo "FAIL: a theorem depends on a nonstandard axiom"; exit 2
fi
echo "PASS: $(grep -cE '^(private )?theorem ' RiseOFB.lean) theorems in RiseOFB.lean checked by Lean"
