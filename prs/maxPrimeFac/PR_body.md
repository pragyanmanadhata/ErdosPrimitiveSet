Adds `Nat.maxPrimeFac`, the largest prime factor of a natural number — the counterpart of
`Nat.minFac` (least prime factor) for the *greatest* prime factor.

## Motivation

`Nat.minFac` is a first-class definition with a rich API, but there is no counterpart for the
largest prime factor: a search of `master` for `maxPrimeFac` / "largest prime factor" / "greatest
prime factor" returns nothing, and the only adjacent object is `Nat.primeFactors : Finset ℕ` with no
distinguished maximum. The largest prime factor `P(n)` is standard in elementary and analytic number
theory (smooth/rough numbers, Dickman's ρ, primitive-set arguments), and a named definition with
basic API removes repeated ad-hoc `primeFactors.max'` boilerplate at use sites.

## What it adds

One definition plus API, all in `Mathlib/Data/Nat/PrimeFin.lean` (which already owns the
`primeFactors` API this builds on):

- `Nat.maxPrimeFac n` — `if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0`
- `maxPrimeFac_zero`, `maxPrimeFac_one` (`@[simp]`, both `= 0`)
- `maxPrimeFac_mem` : `1 < n → maxPrimeFac n ∈ n.primeFactors`
- `maxPrimeFac_prime` : `1 < n → (maxPrimeFac n).Prime`
- `maxPrimeFac_dvd` : `1 < n → maxPrimeFac n ∣ n`
- `maxPrimeFac_pos` : `1 < n → 0 < maxPrimeFac n`
- `le_maxPrimeFac` : `p ∈ n.primeFactors → p ≤ maxPrimeFac n` (maximality)
- `le_maxPrimeFac_of_prime_dvd` : `p.Prime → p ∣ n → n ≠ 0 → p ≤ maxPrimeFac n`
- `maxPrimeFac_le` : `1 < n → maxPrimeFac n ≤ n`
- `Nat.Prime.maxPrimeFac_eq` : `p.Prime → maxPrimeFac p = p` (`@[simp]`)
- `minFac_le_maxPrimeFac` : `1 < n → n.minFac ≤ maxPrimeFac n`
- `maxPrimeFac_le_of_dvd` : `m ∣ n → n ≠ 0 → maxPrimeFac m ≤ maxPrimeFac n`

## Design notes

- **Junk value `0`** mirrors `minFac`'s totality; `0` is chosen because it is never a prime factor,
  so `maxPrimeFac n = 0 ↔ n ≤ 1`.
- **`noncomputable`**: the `dite` is over `Finset.Nonempty`, which is decidable, so a computable
  definition is likely achievable — happy to drop `noncomputable` if preferred.
- **Definition shape** `dite … max' … else 0` was chosen for a clean membership API; equivalent to
  `n.primeFactors.sup id` or `(n.primeFactors.max).getD 0`. Happy to switch on request.

This adds one import to the file — `public import Mathlib.Data.Finset.Max` (for `Finset.max'`) —
inserted in sorted order after `Mathlib.Data.Countable.Defs`. Verified locally against the file's
exact import set to build and to depend only on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
