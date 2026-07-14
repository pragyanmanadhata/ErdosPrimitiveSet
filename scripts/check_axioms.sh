#!/usr/bin/env bash
# Check the axiom footprint of the main theorem.
#
# GOAL (end state): `#print axioms ErdosPrimitive.erdos_primitive` depends on exactly
#
#     [propext, Classical.choice, Quot.sound]
#
# i.e. the three standard axioms of Lean's type theory, and NOTHING else -- in particular no
# `sorryAx` (an unfinished proof) and no project-specific axiom.
#
# STATUS TODAY (Phase 0): the theorem is a `sorry`, so this script *correctly* reports
# `sorryAx` and exits non-zero. That is the intended behaviour -- it is the tripwire that will
# tell us the day the proof is genuinely complete. Run with `--allow-sorry` to downgrade the
# sorryAx finding to a warning (this is what CI does for now, so the pipeline stays green while
# still surfacing any *unexpected* axiom).
#
# Usage:
#   scripts/check_axioms.sh                 # strict: sorryAx => FAIL
#   scripts/check_axioms.sh --allow-sorry   # sorryAx => WARN, other stray axioms => FAIL
set -uo pipefail

cd "$(dirname "$0")/.." || exit 1

ALLOW_SORRY=0
[ "${1:-}" = "--allow-sorry" ] && ALLOW_SORRY=1

# The declarations whose axiom footprint we care about.
#
# The first two are our target theorems (currently `sorry`, hence sorryAx).
#
# The rest are the VENDORED Mertens theorems from PrimeNumberTheoremAnd. They must be
# *completely* clean -- no sorryAx, and above all no `Lean.ofReduceBool`, which is what
# `native_decide` introduces. This matters because PNT+'s OTHER numeric files (LogTables.lean,
# EulerMascheroniBounds.lean) ARE native_decide-contaminated via LeanCert's `interval_decide`
# tactic, and we deliberately did not vendor them. If a future re-vendor accidentally drags in
# that dependency, THIS is the check that catches it. Do not remove these entries.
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
