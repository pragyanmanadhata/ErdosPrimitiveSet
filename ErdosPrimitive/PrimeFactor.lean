/-
Copyright (c) 2026 ErdosPrimitive contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
import Mathlib

/-!
# The largest prime factor `P(a)`

Mathlib has `Nat.minFac` (the *least* prime factor, the paper's `p(a)`) but **no** largest prime
factor — the audit (`AUDIT.md` §3) flagged this as MISSING. This file supplies it and its basic API.
It is pure `Nat`/`Finset` combinatorics, unblocked by the numerics (risk R3).

`P(a)` (paper notation) is `maxPrimeFac a`, defined as the maximum of `a.primeFactors` (a
`Finset ℕ`), with junk value `0` when `a ≤ 1` (no prime factors). We also define `a* = a / P(a)`
(`astar`), the paper's `a^*`.

-- DESIGN QUESTION: named `maxPrimeFac` in the `ErdosPrimitive` namespace (not `Nat.maxPrimeFac`) to
-- avoid claiming a name in Mathlib's `Nat` namespace. If dot-notation `a.maxPrimeFac` is wanted
-- later, we can relocate it. -/

open Finset

namespace ErdosPrimitive

/-- The largest prime factor of `n`, `P(n)` in the paper. Junk value `0` for `n ∈ {0, 1}`
(where `n.primeFactors = ∅`). -/
noncomputable def maxPrimeFac (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

/-- For `1 < n`, `P(n)` is a prime factor of `n`. -/
theorem maxPrimeFac_mem {n : ℕ} (hn : 1 < n) : maxPrimeFac n ∈ n.primeFactors := by
  rw [maxPrimeFac, dif_pos (Nat.nonempty_primeFactors.mpr hn)]
  exact Finset.max'_mem _ _

/-- `P(n)` is prime, for `1 < n`. -/
theorem maxPrimeFac_prime {n : ℕ} (hn : 1 < n) : (maxPrimeFac n).Prime :=
  Nat.prime_of_mem_primeFactors (maxPrimeFac_mem hn)

/-- `P(n)` divides `n`, for `1 < n`. -/
theorem maxPrimeFac_dvd {n : ℕ} (hn : 1 < n) : maxPrimeFac n ∣ n :=
  Nat.dvd_of_mem_primeFactors (maxPrimeFac_mem hn)

/-- `P(n) ≠ 0` for `1 < n`. -/
theorem maxPrimeFac_pos {n : ℕ} (hn : 1 < n) : 0 < maxPrimeFac n :=
  (maxPrimeFac_prime hn).pos

/-- Maximality: every prime factor of `n` is `≤ P(n)`. -/
theorem le_maxPrimeFac {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ maxPrimeFac n := by
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  rw [maxPrimeFac, dif_pos hne]
  exact Finset.le_max' _ p hp

/-- Maximality, stated for a prime dividing `n`: if `p` is prime and `p ∣ n` (with `n ≠ 0`),
then `p ≤ P(n)`. This is the form used in the paper's disjointness arguments. -/
theorem le_maxPrimeFac_of_prime_dvd {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (hn : n ≠ 0) :
    p ≤ maxPrimeFac n :=
  le_maxPrimeFac (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)

/-- `P(n) ≤ n` for `1 < n` (a prime factor is at most `n`). -/
theorem maxPrimeFac_le {n : ℕ} (hn : 1 < n) : maxPrimeFac n ≤ n :=
  Nat.le_of_dvd (by omega) (maxPrimeFac_dvd hn)

/-- The least prime factor is at most the largest: `p(n) ≤ P(n)`, for `1 < n`. -/
theorem minFac_le_maxPrimeFac {n : ℕ} (hn : 1 < n) : n.minFac ≤ maxPrimeFac n :=
  le_maxPrimeFac_of_prime_dvd (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n) (by omega)

/-- Junk values: `P(0) = P(1) = 0`. -/
@[simp] theorem maxPrimeFac_zero : maxPrimeFac 0 = 0 := by simp [maxPrimeFac]
@[simp] theorem maxPrimeFac_one : maxPrimeFac 1 = 0 := by simp [maxPrimeFac]

/-- `P(p) = p` for a prime `p`: its only prime factor is itself. -/
@[simp] theorem maxPrimeFac_prime_eq {p : ℕ} (hp : p.Prime) : maxPrimeFac p = p := by
  refine le_antisymm ?_ (le_maxPrimeFac (Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.pos.ne'⟩))
  have hp1 : 1 < p := hp.one_lt
  have := maxPrimeFac_dvd hp1
  rcases (Nat.dvd_prime hp).mp this with h | h
  · exact absurd h (maxPrimeFac_prime hp1).ne_one
  · exact h.le

/-! ## `a* = a / P(a)` -/

/-- `a* = a / P(a)`, the paper's `a^*` — `a` with its largest prime factor divided out once
(a plain division, **not** `ordCompl`, which would strip the whole prime power). -/
noncomputable def astar (n : ℕ) : ℕ := n / maxPrimeFac n

/-- `a* · P(a) = a` for `1 < a`, since `P(a) ∣ a`. -/
theorem astar_mul_maxPrimeFac {n : ℕ} (hn : 1 < n) : astar n * maxPrimeFac n = n :=
  Nat.div_mul_cancel (maxPrimeFac_dvd hn)

/-- `a* < a` for `1 < a` (dividing by the prime `P(a) ≥ 2` strictly shrinks a positive number). -/
theorem astar_lt {n : ℕ} (hn : 1 < n) : astar n < n :=
  Nat.div_lt_self (by omega) (maxPrimeFac_prime hn).one_lt

end ErdosPrimitive
