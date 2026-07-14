#!/usr/bin/env python3
"""Vendor Mertens' theorems from PrimeNumberTheoremAnd into ErdosPrimitive/Vendor/PNT/.

WHY THIS SCRIPT EXISTS
----------------------
PrimeNumberTheoremAnd (PNT+) proves all three of Mertens' theorems, sorry-free and
native_decide-free, under Apache-2.0. We need them. But PNT+ pins
`leanprover/lean4:v4.31.0` and we are on `v4.32.0`, and Lake demands an exact toolchain
match -- so it cannot be a Lake dependency. We therefore COPY, and this script is the copy,
so that re-vendoring against a newer PNT+ is a re-run rather than an archaeology project.

Every transformation below is MECHANICAL. None of them changes a mathematical statement or
a proof step. They fall into three classes:

  (A) De-blueprinting. PNT+ annotates results with `@[blueprint ...]` attributes and
      `blueprint_comment` commands, both from the `Architect` DSL. That is documentation
      metadata for *their* blueprint, and pulling in `Architect` would be a new Lake
      dependency for zero mathematical gain. Stripped.

  (B) Upstreaming. PNT+'s `section IntegralTest` (the integral test for antitone functions)
      was UPSTREAMED into Mathlib and now ships in v4.32.0's
      `Mathlib/Analysis/SumIntegralComparisons.lean` -- essentially verbatim. Keeping PNT+'s
      copy produces "has already been declared". Deleted, with two signature drifts fixed at
      the call sites:
        * `AntitoneOn.summable_of_integrable` was renamed
          -> `AntitoneOn.summable_of_integrableOn_Ioi_zero`
        * `AntitoneOn.sum_range_le_integral`'s `N` became implicit
      (This is a good sign, not a bad one: it is the PNT+ -> Mathlib pipeline working.)

  (C) Tactic drift. `gcongr` in v4.32.0 discharges the `0 ≤ Λ d` side goal by itself, so the
      `· exact vonMangoldt_nonneg` bullets that fed it are now stale ("no goals to be
      solved"). Removed.

Usage:  python3 scripts/vendor_pnt.py /path/to/PrimeNumberTheoremAnd
"""
import os
import re
import subprocess
import sys

DEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..",
                    "ErdosPrimitive", "Vendor", "PNT")


def strip_blueprint_attrs(src: str) -> str:
    """Remove `@[blueprint ...]` blocks.

    These span many lines and embed `/-- ... -/` docstrings which themselves contain
    brackets, so a regex cannot do it: we bracket-match, skipping over block comments.
    """
    out, i, n = [], 0, len(src)
    while i < n:
        if src.startswith('@[blueprint', i):
            depth, j = 0, i + 1                      # j sits on the '['
            while j < n:
                if src.startswith('/-', j):          # skip a nested block comment wholesale
                    d2, j = 1, j + 2
                    while j < n and d2:
                        if src.startswith('/-', j):
                            d2 += 1; j += 2
                        elif src.startswith('-/', j):
                            d2 -= 1; j += 2
                        else:
                            j += 1
                    continue
                c = src[j]
                if c == '[':
                    depth += 1
                elif c == ']':
                    depth -= 1
                    if depth == 0:
                        j += 1
                        break
                j += 1
            while j < n and src[j] in ' \t':
                j += 1
            if j < n and src[j] == '\n':
                j += 1
            i = j
            continue
        out.append(src[i])
        i += 1
    return ''.join(out)


def strip_blueprint_comments(src: str) -> str:
    """Remove `blueprint_comment /-- ... -/` commands (Architect DSL)."""
    out, i, n = [], 0, len(src)
    while i < n:
        if src.startswith('blueprint_comment', i):
            j = i + len('blueprint_comment')
            while j < n and src[j] in ' \t\n':
                j += 1
            if src.startswith('/-', j):
                d, j = 1, j + 2
                while j < n and d:
                    if src.startswith('/-', j):
                        d += 1; j += 2
                    elif src.startswith('-/', j):
                        d -= 1; j += 2
                    else:
                        j += 1
            while j < n and src[j] in ' \t':
                j += 1
            if j < n and src[j] == '\n':
                j += 1
            i = j
            continue
        out.append(src[i])
        i += 1
    return ''.join(out)


def drop_integral_test_section(src: str) -> str:
    """Delete `section IntegralTest ... end IntegralTest` -- now in Mathlib (see (B))."""
    start = src.index('section IntegralTest')
    end = src.index('end IntegralTest') + len('end IntegralTest')
    return src[:start] + ('-- [vendor] `section IntegralTest` removed: upstreamed into Mathlib\n'
                          '-- v4.32.0 as `Mathlib/Analysis/SumIntegralComparisons.lean`.\n'
                          '-- See scripts/vendor_pnt.py, note (B).') + src[end:]


HEADER = """/-
Copyright (c) The PrimeNumberTheoremAnd contributors.
Released under the Apache 2.0 license.

VENDORED from PrimeNumberTheoremAnd -- https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
  commit  {rev}
  file    {orig}
  license Apache-2.0 (full text in LICENSES/PrimeNumberTheoremAnd-LICENSE)

Vendored rather than depended on because PNT+ pins `leanprover/lean4:v4.31.0` and this project
is on `v4.32.0`; Lake requires an exact toolchain match. See AUDIT.md.

This file is MACHINE-GENERATED by `scripts/vendor_pnt.py` from the upstream source. All local
changes are mechanical (de-blueprinting, deleting code that Mathlib has since absorbed, and
tactic-drift fixes); no mathematical statement or proof step was altered. The script documents
each class of change.

DO NOT hand-edit. If something here is wrong, it is wrong upstream: fix it there and re-run the
script. Hand edits will be silently destroyed on the next re-vendor.
-/
"""


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    P = sys.argv[1]
    rev = subprocess.run(["git", "-C", P, "rev-parse", "HEAD"],
                         capture_output=True, text=True, check=True).stdout.strip()
    os.makedirs(DEST, exist_ok=True)

    # --- EulerMaclaurin: taken verbatim (only the provenance banner is added) --------------
    orig = "PrimeNumberTheoremAnd/EulerMaclaurin.lean"
    src = open(os.path.join(P, orig), encoding="utf-8").read()
    hdr = HEADER.format(rev=rev, orig=orig)
    # a `module` header must remain the very first token in the file
    k = src.index("module") + len("module")
    src = src[:k] + "\n\n" + hdr + src[k:]
    open(os.path.join(DEST, "EulerMaclaurin.lean"), "w", encoding="utf-8").write(src)
    print("EulerMaclaurin.lean: verbatim + banner")

    # --- Mertens ---------------------------------------------------------------------------
    orig = "PrimeNumberTheoremAnd/IEANTN/Mertens.lean"
    src = open(os.path.join(P, orig), encoding="utf-8").read()
    n_attr = src.count("@[blueprint")
    n_cmt = src.count("blueprint_comment")

    src = strip_blueprint_attrs(src)                                          # (A)
    src = strip_blueprint_comments(src)                                       # (A)
    src = re.sub(r"^import Architect\s*$\n?", "", src, flags=re.M)            # (A)
    src = drop_integral_test_section(src)                                     # (B)

    # (B) call-site fixes for the two signature drifts
    src = src.replace(".summable_of_integrable ", ".summable_of_integrableOn_Ioi_zero ")

    # (C) `gcongr` now discharges `0 ≤ Λ d` itself; the feeding bullets are stale.
    src = re.sub(r"[ \t]*·[ \t]*exact vonMangoldt_nonneg\n(?=[ \t]*·)", "", src)

    src = re.sub(r"^import PrimeNumberTheoremAnd\.EulerMaclaurin\s*$",
                 "import ErdosPrimitive.Vendor.PNT.EulerMaclaurin", src, flags=re.M)

    src = HEADER.format(rev=rev, orig=orig) + "\n" + src
    open(os.path.join(DEST, "Mertens.lean"), "w", encoding="utf-8").write(src)
    print(f"Mertens.lean: stripped {n_attr} @[blueprint] attrs, {n_cmt} blueprint_comment(s); "
          f"dropped IntegralTest; {len(src.splitlines())} lines")

    # --- license ---------------------------------------------------------------------------
    lic = os.path.join(os.path.dirname(DEST), "..", "..", "LICENSES")
    os.makedirs(lic, exist_ok=True)
    with open(os.path.join(P, "LICENSE"), encoding="utf-8") as f:
        open(os.path.join(lic, "PrimeNumberTheoremAnd-LICENSE"), "w", encoding="utf-8").write(f.read())
    print(f"vendored at PNT+ commit {rev}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
