/-
Copyright (c) 2026 ErdosPrimitive contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
import Mathlib

/-!
# Definitions for the Erdős primitive set conjecture

A set of integers greater than `1` is primitive if no member divides another. Erdős proved
that `f(A) = ∑_{a ∈ A} 1/(a log a)` is uniformly bounded over primitive sets and asked whether
the primes attain the supremum. Lichtman's proof is the subject of this formalization.

The target is `ErdosPrimitive.erdos_primitive` in `ErdosPrimitive/Main.lean`:
`IsPrimitive A → erdosSum A ≤ erdosConstant`.

This file contains definitions only. Basic properties are proved in `Basic.lean`; unfinished
statements are confined to `Main.lean`. Open design choices below are marked
`-- DESIGN QUESTION:` for the maintainer.

## References

J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, arXiv:2202.02384.
The local source, `references/arxiv-2202.02384/EPSC15.tex`, is byte-identical to the arXiv
e-print. Citations of the form "source line N" refer to that file. See
`references/paper_outline.md` for the proof outline, `AUDIT.md` for dependencies, and
`STATUS.md` for progress.
-/

open scoped ENNReal

namespace ErdosPrimitive

/-! ## Primitivity -/

/-- A set `A ⊆ ℕ` is primitive if every element is at least `2` and no distinct members
divide one another (source line 110).

The lower bound matches the paper's domain `ℤ_{>1}`. Without it, the divisibility antichain
condition also admits `{0}` and `{1}`: every natural divides `0`, and `1` divides every
natural. Both exceptional sets have Erdős sum zero. Keeping the lower bound rules them out
and gives positive logarithms for members of `A`.

The strict-implicit binders `⦃a b⦄` follow `Set.Pairwise`: the membership arguments infer
`a` and `b`, so the antichain clause can be applied as `hA.2 ha hb hdvd`. -/
def IsPrimitive (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 2 ≤ a) ∧ ∀ ⦃a b⦄, a ∈ A → b ∈ A → a ∣ b → a = b

/-! ## The Erdős weight and the sums -/

/-- The Erdős weight `f(n) = 1 / (n log n)`, valued in `ℝ≥0∞`.

The extended nonnegative reals let `∑'` represent a possibly infinite sum. In `ℝ`, the sum
of a nonsummable family is defined to be `0`, so the real-valued inequality alone would not
rule out divergence. Here a divergent sum is `⊤`; together with `erdosConstant_lt_top`, the
main inequality therefore implies convergence and Erdős's uniform boundedness theorem.

This choice also gives monotonicity under set inclusion and sums over disjoint unions
without summability hypotheses. The trade-off is that real-valued arguments need
`ENNReal.ofReal` / `ENNReal.toReal` conversions and care with truncated subtraction.
`erdos_primitive_real` in `Main.lean` states the real-valued corollary.

-- DESIGN QUESTION: confirm that `ℝ≥0∞` remains the primary formulation and the real-valued
-- statement, with explicit summability results, remains a corollary.

At `n = 0, 1`, the weight is zero: `Real.log 0 = Real.log 1 = 0` and division by zero in Lean
returns zero. For `n ≥ 2`, both `n` and `Real.log n` are positive. Thus the argument of
`ENNReal.ofReal` is nonnegative for every natural `n`; no truncation occurs. These facts are
proved in `Basic.lean`. -/
noncomputable def erdosWeight (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / ((n : ℝ) * Real.log n))

/-- The real-valued Erdős weight `f(n) = 1/(n log n)`.

By definition, `erdosWeight n = ENNReal.ofReal (erdosWeightReal n)`.

-- DESIGN QUESTION: keep this helper for the real-valued corollary, or use
-- `(erdosWeight n).toReal` throughout? The helper avoids conversion lemmas in statements. -/
noncomputable def erdosWeightReal (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.log n)

/-- `f(A) = ∑_{a ∈ A} 1/(a log a)`, summed over the subtype `↥A`.

-- DESIGN QUESTION: retain the subtype sum, or use `∑' n : ℕ, A.indicator erdosWeight n`?
-- They agree by `tsum_subtype`. The subtype form follows the current specification;
-- the indicator form may be useful for reindexing without subtype coercions. A local
-- bridge lemma would allow either form in proofs. -/
noncomputable def erdosSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' a : A, erdosWeight (a : ℕ)

/-- The Erdős constant `f(𝒫) = ∑_p 1/(p log p)`.

The paper gives `f(𝒫) = 1.6366…` (source line 129), citing H. Cohen's computation.
`Nat.Primes` is the subtype `{p : ℕ // p.Prime}` (`Mathlib/Data/Nat/Prime/Defs.lean:443`).

-- DESIGN QUESTION: retain this definition over `Nat.Primes`, or define the constant as
-- `erdosSum {p | Nat.Prime p}`? The existing definition is unchanged. The two forms are
-- definitionally equal; `erdosConstant_eq_erdosSum_setOf_prime` in `Main.lean` proves this
-- with `rfl`. -/
noncomputable def erdosConstant : ℝ≥0∞ :=
  ∑' p : Nat.Primes, erdosWeight (p : ℕ)

end ErdosPrimitive
