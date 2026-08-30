/-
Copyright (c) 2026 ErdosPrimitive contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
import ErdosPrimitive.Defs

/-!
# The Erdős primitive set conjecture

This file contains the target theorem and its immediate corollaries. Seven statements
remain unfinished; the index-type identity is proved. This is the only file allowed to
contain `sorry`, as checked by `scripts/count_sorries.sh`.

## Proof outline (source §4, lines 586–592)

Lichtman's Theorem 1.2 splits on whether `2 ∈ A`:

* If `2 ∈ A`, primitivity excludes all other even elements. Theorem 1.3, which says every
  odd prime is Erdős strong, gives
  `f(A) = f(2) + ∑_{p > 2} f(A_p) ≤ f(2) + ∑_{p > 2} f(p) = f(𝒫)`.
* If `2 ∉ A`, Theorem 4.4 gives `f(A) < 1.60`. A certified lower bound
  `1.60 < f(𝒫)` then finishes the argument.

The second branch requires `erdosConstant_gt`. Since the prime-sum tail decays only like
`1/log X`, direct partial sums are costly; the planned proof combines a moderate partial
sum with an explicit Mertens-type tail bound. See `AUDIT.md` and `experiments/R2/report.md`.

Theorem 1.2 does not depend on Theorem 1.5 or §§5–6. The full dependency outline is in
`references/paper_outline.md`.
-/

open scoped ENNReal

namespace ErdosPrimitive

/-! ## The main theorem -/

/-- The Erdős primitive set conjecture (Lichtman, arXiv:2202.02384, Theorem 1.2).

For every primitive set `A`, the Erdős sum is at most its value on the primes. Together
with `erdosConstant_lt_top`, this also implies convergence and uniform boundedness of
these sums. -/
theorem erdos_primitive (A : Set ℕ) (hA : IsPrimitive A) : erdosSum A ≤ erdosConstant := by
  sorry

/-! ## Side statements -/

/-- The Erdős constant is finite. This makes the main inequality a finite bound and
allows passage to the real-valued corollary. -/
theorem erdosConstant_lt_top : erdosConstant < ⊤ := by
  sorry

/-- The Erdős constant is the Erdős sum of the set of primes.
`Nat.Primes` and `↥{p : ℕ | p.Prime}` are definitionally equal. -/
theorem erdosConstant_eq_erdosSum_setOf_prime :
    erdosConstant = erdosSum {p : ℕ | p.Prime} := rfl

/-! ### Numeric bounds on `erdosConstant`

The paper records `f(𝒫) = 1.6366…` (source line 129), citing H. Cohen. The lower bound
`1.60 < f(𝒫)` is needed for the `2 ∉ A` branch. The upper bound `f(𝒫) < 1.637` is a separate
estimate and is not used by the main theorem. Both require control of the prime-sum tail.

-- DESIGN QUESTION: retain the exact rational targets `8/5` and `1637/1000`? The lower
-- target `8/5 = 1.6` suffices for Theorem 4.4; a sharper target would require more
-- numerical work without strengthening the main theorem. -/

/-- Lower bound `1.60 < f(𝒫)`, used in the `2 ∉ A` branch of the main theorem. -/
theorem erdosConstant_gt : ENNReal.ofReal (8 / 5) < erdosConstant := by
  sorry

/-- Upper bound `f(𝒫) < 1.637`, stated separately from the main theorem. -/
theorem erdosConstant_lt : erdosConstant < ENNReal.ofReal (1637 / 1000) := by
  sorry

/-! ## Real-valued corollary

Convergence is stated separately so that the real sums have their usual meaning. -/

/-- The real Erdős series of a primitive set converges (Erdős, 1935).
This follows from `erdos_primitive` and `erdosConstant_lt_top`. -/
theorem summable_erdosWeightReal_of_isPrimitive {A : Set ℕ} (hA : IsPrimitive A) :
    Summable fun a : A => erdosWeightReal (a : ℕ) := by
  sorry

/-- The primes' own series converges. -/
theorem summable_erdosWeightReal_primes :
    Summable fun p : Nat.Primes => erdosWeightReal (p : ℕ) := by
  sorry

/-- The Erdős primitive set conjecture, real-valued form.

For every primitive set `A`,  `∑_{a ∈ A} 1/(a log a) ≤ ∑_p 1/(p log p)`. -/
theorem erdos_primitive_real (A : Set ℕ) (hA : IsPrimitive A) :
    ∑' a : A, erdosWeightReal (a : ℕ) ≤ ∑' p : Nat.Primes, erdosWeightReal (p : ℕ) := by
  sorry

end ErdosPrimitive
