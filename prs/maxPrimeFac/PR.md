# Mathlib PR: `Nat.maxPrimeFac` — the largest prime factor

**Status:** content authored + compile-verified against pinned Mathlib `v4.32.0` (see `verify.lean`).
Ready to apply to `master` and submit. The final fork/build/`gh pr create` step needs the
submitter's GitHub identity — steps below.

---

## Title

`feat(Data/Nat/PrimeFin): add Nat.maxPrimeFac, the largest prime factor`

## Motivation

`Nat.minFac` (least prime factor) is a first-class Mathlib definition with a rich API. There is
**no** counterpart for the *largest* prime factor: a search of `master` (`v4.33.0-rc1`) for
`maxPrimeFac` / "largest prime factor" / "greatest prime factor" returns nothing, and the only
adjacent object is the `Nat.primeFactors : Finset ℕ` set with no distinguished maximum.

The largest prime factor `P(n)` is standard in elementary and analytic number theory (smooth/rough
numbers, the function `P⁺`, Erdős-type primitive-set arguments, Dickman's ρ, etc.). Having it as a
named `def` with the basic API — membership, primality, divisibility, maximality, the `minFac ≤
maxPrimeFac` sandwich, and monotonicity under divisibility — removes repeated ad-hoc
`primeFactors.max'` boilerplate at use sites.

This addition arose while formalizing Lichtman's proof of the Erdős primitive-set conjecture, where
`P(a)` indexes the "L-multiples" construction; but nothing here is project-specific.

## What it adds

A single `def` plus 12 lemmas, all in `namespace Nat`, appended to `Mathlib/Data/Nat/PrimeFin.lean`
(which already owns the `primeFactors` API this builds on):

| Declaration | Statement |
|---|---|
| `maxPrimeFac n` | `if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0` |
| `maxPrimeFac_zero` / `maxPrimeFac_one` | `= 0` (both `@[simp]`) |
| `maxPrimeFac_mem` | `1 < n → maxPrimeFac n ∈ n.primeFactors` |
| `maxPrimeFac_prime` | `1 < n → (maxPrimeFac n).Prime` |
| `maxPrimeFac_dvd` | `1 < n → maxPrimeFac n ∣ n` |
| `maxPrimeFac_pos` | `1 < n → 0 < maxPrimeFac n` |
| `le_maxPrimeFac` | `p ∈ n.primeFactors → p ≤ maxPrimeFac n` (maximality) |
| `le_maxPrimeFac_of_prime_dvd` | `p.Prime → p ∣ n → n ≠ 0 → p ≤ maxPrimeFac n` |
| `maxPrimeFac_le` | `1 < n → maxPrimeFac n ≤ n` |
| `Prime.maxPrimeFac_eq` | `p.Prime → maxPrimeFac p = p` (`@[simp]`) |
| `minFac_le_maxPrimeFac` | `1 < n → n.minFac ≤ maxPrimeFac n` |
| `maxPrimeFac_le_of_dvd` | `m ∣ n → n ≠ 0 → maxPrimeFac m ≤ maxPrimeFac n` |

The exact block to paste is the `namespace Nat … end Nat` section of `verify.lean` (verbatim; the
copyright header, `import Mathlib`, and `#print axioms` lines are staging-only).

## Design notes (anticipated review points)

- **Junk value `0`.** Mirrors `minFac`'s totality; `0` is chosen because it is never a prime factor,
  so `maxPrimeFac n = 0 ↔ n ≤ 1`. (Contrast `minFac`, whose junk values are `minFac 0 = 2`,
  `minFac 1 = 1`; `0` is the cleaner sentinel here since it is order-minimal.)
- **`noncomputable`.** The `dite` is over `Finset.Nonempty`, which is decidable, so a `computable`
  definition is likely achievable; I kept `noncomputable` for a guaranteed-green first cut and am
  happy to drop it if reviewers prefer.
- **Definition shape.** `dite … max' … else 0` was chosen for a clean membership API. Alternatives
  (`n.primeFactors.sup id`, or `(n.primeFactors.max).getD 0`) are equivalent; happy to switch if a
  maintainer has a preference.
- **Naming.** `maxPrimeFac` parallels `minFac`. `Prime.maxPrimeFac_eq` uses dot-notation on `Prime`.

## Placement

Append the block to `Mathlib/Data/Nat/PrimeFin.lean`, after the existing `primeFactors_mono` /
`nonempty_primeFactors` lemmas, inside the file's existing `namespace Nat` / `open Finset` scope.
No new imports are needed (`Finset.max'`, `Finset.le_max'`, `Nat.minFac_*`, `Nat.dvd_prime` are all
already in that file's transitive closure). The file uses the module system (`module` /
`public import` / `@[expose] public section`) — the added declarations need no per-declaration
annotations beyond what the surrounding section already provides.

## Verification done here

`verify.lean` re-proves every declaration against the project's pinned Mathlib `v4.32.0`
(whose `primeFactors` API is byte-identical to `master`'s for everything used). It ends with
`#print axioms` on the def and the three most-derived lemmas; all must report exactly
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `native_decide`/`Lean.ofReduceBool`).

## Submission steps (for the maintainer with a GitHub identity)

```bash
# 1. Fork + clone mathlib4 (or use an existing fork), on master.
gh repo fork leanprover-community/mathlib4 --clone
cd mathlib4
git checkout -b nat-maxprimefac master

# 2. Paste the `namespace Nat … end Nat` block from prs/maxPrimeFac/verify.lean
#    into Mathlib/Data/Nat/PrimeFin.lean (after primeFactors_mono), matching the
#    file's module-system style. Do NOT copy the import/header/#print lines.

# 3. Build just the touched module (fast; reuses the mathlib cache):
lake exe cache get
lake build Mathlib.Data.Nat.PrimeFin

# 4. Lint:
lake exe runLinter Mathlib.Data.Nat.PrimeFin

# 5. Commit + open the PR:
git add Mathlib/Data/Nat/PrimeFin.lean
git commit -m "feat(Data/Nat/PrimeFin): add Nat.maxPrimeFac, the largest prime factor"
git push -u origin nat-maxprimefac
gh pr create --repo leanprover-community/mathlib4 \
  --title "feat(Data/Nat/PrimeFin): add Nat.maxPrimeFac, the largest prime factor" \
  --body-file prs/maxPrimeFac/PR.md
```

Then post the PR link in the Zulip `#PR reviews` / `#new members` stream per Mathlib convention, and
add the `t-number-theory` topic label.
