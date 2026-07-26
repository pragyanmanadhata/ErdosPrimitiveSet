/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
import Mathlib

/-!
# PR staging + compile-verification: `Nat.maxPrimeFac` (largest prime factor)

This standalone file re-proves, against the project's pinned Mathlib **v4.32.0**, the exact
declarations proposed for upstreaming into `Mathlib/Data/Nat/PrimeFin.lean` (whose `primeFactors`
API — including `primeFactors_mono`, `nonempty_primeFactors`, `mem_primeFactors` — is identical in
`master`, currently `v4.33.0-rc1`). It exists only to guarantee the PR block compiles and is
axiom-clean; the block to submit is the `namespace Nat … end Nat` section below, verbatim.

`Nat.minFac` (least prime factor) is a Mathlib def with rich API; there is **no** dual for the
largest prime factor (confirmed: 0 hits for `maxPrimeFac` across `master`). This adds it.

See `prs/maxPrimeFac/PR.md` for placement, motivation, and the submission steps.
-/

open Finset

namespace Nat

variable {m n p : ℕ}

/-- The largest prime factor of `n`, or `0` when `n` has no prime factors (i.e. `n = 0` or `n = 1`).
This is the counterpart of `Nat.minFac` for the *greatest* prime factor. -/
noncomputable def maxPrimeFac (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

@[simp] lemma maxPrimeFac_zero : maxPrimeFac 0 = 0 := by simp [maxPrimeFac]

@[simp] lemma maxPrimeFac_one : maxPrimeFac 1 = 0 := by simp [maxPrimeFac]

lemma maxPrimeFac_mem (hn : 1 < n) : maxPrimeFac n ∈ n.primeFactors := by
  rw [maxPrimeFac, dif_pos (nonempty_primeFactors.mpr hn)]
  exact Finset.max'_mem _ _

lemma maxPrimeFac_prime (hn : 1 < n) : (maxPrimeFac n).Prime :=
  prime_of_mem_primeFactors (maxPrimeFac_mem hn)

lemma maxPrimeFac_dvd (hn : 1 < n) : maxPrimeFac n ∣ n :=
  dvd_of_mem_primeFactors (maxPrimeFac_mem hn)

lemma maxPrimeFac_pos (hn : 1 < n) : 0 < maxPrimeFac n :=
  (maxPrimeFac_prime hn).pos

/-- Every prime factor of `n` is at most `maxPrimeFac n`. -/
lemma le_maxPrimeFac (hp : p ∈ n.primeFactors) : p ≤ maxPrimeFac n := by
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  rw [maxPrimeFac, dif_pos hne]
  exact Finset.le_max' _ p hp

/-- A prime dividing a nonzero `n` is at most `maxPrimeFac n`. -/
lemma le_maxPrimeFac_of_prime_dvd (hp : p.Prime) (hdvd : p ∣ n) (hn : n ≠ 0) :
    p ≤ maxPrimeFac n :=
  le_maxPrimeFac (mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)

lemma maxPrimeFac_le (hn : 1 < n) : maxPrimeFac n ≤ n :=
  le_of_dvd (by omega) (maxPrimeFac_dvd hn)

@[simp] lemma Prime.maxPrimeFac_eq (hp : p.Prime) : maxPrimeFac p = p := by
  refine le_antisymm ?_ (le_maxPrimeFac hp.mem_primeFactors_self)
  rcases (dvd_prime hp).mp (maxPrimeFac_dvd hp.one_lt) with h | h
  · exact absurd h (maxPrimeFac_prime hp.one_lt).ne_one
  · exact h.le

/-- The least prime factor is at most the greatest: `minFac n ≤ maxPrimeFac n`. -/
lemma minFac_le_maxPrimeFac (hn : 1 < n) : n.minFac ≤ maxPrimeFac n :=
  le_maxPrimeFac_of_prime_dvd (minFac_prime (by omega)) (minFac_dvd n) (by omega)

/-- `maxPrimeFac` is monotone under divisibility. -/
lemma maxPrimeFac_le_of_dvd (hmn : m ∣ n) (hn : n ≠ 0) : maxPrimeFac m ≤ maxPrimeFac n := by
  by_cases hm : 1 < m
  · exact le_maxPrimeFac (primeFactors_mono hmn hn (maxPrimeFac_mem hm))
  · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp

end Nat

/-! ### Axiom check (must be the standard three) -/
#print axioms Nat.maxPrimeFac
#print axioms Nat.maxPrimeFac_le_of_dvd
#print axioms Nat.Prime.maxPrimeFac_eq
#print axioms Nat.minFac_le_maxPrimeFac
