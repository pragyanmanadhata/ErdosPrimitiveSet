#!/usr/bin/env bash
# Count `sorry`s in the project's own Lean sources (never in .lake/).
#
# Project invariant (see CLAUDE.md): every `sorry` must live in a *designated stub*.
# Today the designated stubs are exactly the theorems in ErdosPrimitive/Main.lean.
# A `sorry` anywhere else is a bug and fails this script.
#
# Counting is done on Lean source with comments STRIPPED, so that prose like
# "every theorem here is `sorry`" in a docstring does not inflate the count. We count genuine
# `sorry` terms/tactics only.
#
# Portability: must run on macOS's bash 3.2 (no `mapfile`) as well as CI's bash 5.
#
# Usage:
#   scripts/count_sorries.sh          # report + enforce the invariant
#   scripts/count_sorries.sh --list   # also print every occurrence (file:line)
set -uo pipefail

cd "$(dirname "$0")/.." || exit 1

# Files allowed to contain `sorry`. Keep this list SHORT and shrink it over time.
ALLOWED_SORRY_FILES=(
  "ErdosPrimitive/Main.lean"
)

# Collect the project's own Lean sources (bash 3.2: no mapfile).
SRC_FILES=()
while IFS= read -r f; do
  [ -n "$f" ] && SRC_FILES+=("$f")
done < <(
  { [ -f ErdosPrimitive.lean ] && echo "ErdosPrimitive.lean"
    find ErdosPrimitive -name '*.lean' 2>/dev/null
  } | sort -u
)

if [ "${#SRC_FILES[@]}" -eq 0 ]; then
  echo "FAIL: found no Lean sources to scan (wrong working directory?)" >&2
  exit 1
fi

# Strip Lean comments, then count the `sorry` token. Emits "line:count" per matching line.
#   - block comments  /- ... -/   (covers docstrings /-- ... -/ and section headers /-! ... -/), nested
#   - line comments   -- ...
strip_and_find() {
  python3 - "$1" <<'PY'
import re, sys
src = open(sys.argv[1], encoding='utf-8').read()
out, i, depth, n = [], 0, 0, len(src)
while i < n:
    if src.startswith('/-', i):
        depth += 1; i += 2; continue
    if src.startswith('-/', i) and depth:
        depth -= 1; i += 2; out.append(' '); continue
    if depth:
        out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
    if src.startswith('--', i):                      # line comment
        j = src.find('\n', i)
        if j == -1:
            break
        out.append('\n'); i = j + 1; continue
    out.append(src[i]); i += 1
code = ''.join(out)
for ln, line in enumerate(code.split('\n'), 1):
    c = len(re.findall(r'(?<![A-Za-z0-9_.])sorry(?![A-Za-z0-9_])', line))
    if c:
        print(f'{ln}:{c}')
PY
}

total=0
violations=0
OCCURRENCES=()

printf '%-46s %s\n' "FILE" "SORRIES"
printf '%s\n' "------------------------------------------------------"
for f in "${SRC_FILES[@]}"; do
  n=0
  while IFS=: read -r ln c; do
    [ -z "${c:-}" ] && continue
    n=$((n + c))
    OCCURRENCES+=("$f:$ln")
  done < <(strip_and_find "$f")

  total=$((total + n))
  [ "$n" -eq 0 ] && continue

  allowed=0
  for a in "${ALLOWED_SORRY_FILES[@]}"; do
    [ "$f" = "$a" ] && allowed=1
  done
  if [ "$allowed" -eq 1 ]; then
    printf '%-46s %s\n' "$f" "$n"
  else
    printf '%-46s %s   <-- NOT A DESIGNATED STUB FILE\n' "$f" "$n"
    violations=$((violations + n))
  fi
done

printf '%s\n' "------------------------------------------------------"
printf '%-46s %s\n' "TOTAL" "$total"
echo

if [ "${1:-}" = "--list" ] && [ "${#OCCURRENCES[@]}" -gt 0 ]; then
  echo "Occurrences:"
  for o in "${OCCURRENCES[@]}"; do printf '  %s\n' "$o"; done
  echo
fi

if [ "$violations" -gt 0 ]; then
  echo "FAIL: $violations sorry(s) outside the designated stub files:"
  for a in "${ALLOWED_SORRY_FILES[@]}"; do printf '  - %s\n' "$a"; done
  exit 1
fi

echo "OK: all $total sorry(s) are inside designated stub files."
exit 0
