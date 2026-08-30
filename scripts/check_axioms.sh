#!/usr/bin/env bash
# Check the axiom dependencies of the target and vendored theorems.
#
# Finished proofs may use only propext, Classical.choice, and Quot.sound.
# The unfinished targets also depend on sorryAx. --allow-sorry reports that
# dependency as a warning; other unexpected axioms remain errors.
#
# Usage:
#   scripts/check_axioms.sh                 # strict: sorryAx => FAIL
#   scripts/check_axioms.sh --allow-sorry   # sorryAx => WARN, other stray axioms => FAIL
set -uo pipefail

cd "$(dirname "$0")/.." || exit 1

ALLOW_SORRY=0
[ "${1:-}" = "--allow-sorry" ] && ALLOW_SORRY=1

# The first two declarations are unfinished targets.
# The vendored Mertens results must remain free of sorryAx and Lean.ofReduceBool.
# PNT+'s LogTables and EulerMascheroniBounds use native_decide through LeanCert
# and are deliberately excluded. Keep these entries so a dependency change
# during regeneration is detected.
DECLS=(
  "ErdosPrimitive.erdos_primitive"
  "ErdosPrimitive.erdos_primitive_real"
  "Mertens.sum_log_prime_div_eq"
  "Mertens.sum_prime_div_eq"
  "Mertens.E₂p.abs_le"
  "Mertens.E₃.bound'''"
)

# The only axioms permitted in a finished proof.
ALLOWED='propext|Classical.choice|Quot.sound'

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
PROBE="$TMP/AxiomProbe.lean"

{
  echo "import ErdosPrimitive.Main"
  echo "import ErdosPrimitive.Vendor.PNT.Mertens"
  for d in "${DECLS[@]}"; do
    echo "#print axioms $d"
  done
} > "$PROBE"

echo "Probing axiom footprint (this loads all of Mathlib; expect a few minutes)..."
OUT="$(lake env lean "$PROBE" 2>&1)"
RC=$?

if [ $RC -ne 0 ] && ! grep -q "depends on axioms" <<< "$OUT"; then
  echo "FAIL: could not elaborate the probe file."
  echo "$OUT"
  exit 1
fi

echo
echo "$OUT"
echo

status=0
had_sorry=0

# Each `#print axioms X` prints a line: "'X' depends on axioms: [a, b, c]"
while IFS= read -r line; do
  case "$line" in
    *"depends on axioms"*)
      axioms="${line#*: }"
      axioms="${axioms#[}"; axioms="${axioms%]}"
      IFS=',' read -ra parts <<< "$axioms"
      for ax in "${parts[@]}"; do
        ax="$(echo "$ax" | xargs)"   # trim
        [ -z "$ax" ] && continue
        if [ "$ax" = "sorryAx" ]; then
          had_sorry=1
        elif ! grep -Eq "^($ALLOWED)$" <<< "$ax"; then
          echo "FAIL: unexpected axiom: $ax"
          status=1
        fi
      done
      ;;
    *"does not depend on any axioms"*)
      : # fine
      ;;
  esac
done <<< "$OUT"

if [ "$had_sorry" -eq 1 ]; then
  if [ "$ALLOW_SORRY" -eq 1 ]; then
    echo "WARN: depends on sorryAx -- the proof is incomplete (expected during Phase 0/1)."
  else
    echo "FAIL: depends on sorryAx -- the proof is incomplete."
    status=1
  fi
fi

if [ "$status" -eq 0 ] && [ "$had_sorry" -eq 0 ]; then
  echo "OK: axiom footprint is exactly [propext, Classical.choice, Quot.sound]."
  echo "    The proof is COMPLETE and axiom-clean."
elif [ "$status" -eq 0 ]; then
  echo "OK: no unexpected axioms (but see the sorryAx warning above)."
fi

exit $status
