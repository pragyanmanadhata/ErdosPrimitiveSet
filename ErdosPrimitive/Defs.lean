/-
Copyright (c) 2026 ErdosPrimitive contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
import Mathlib

/-!
# Definitions for the Erdős primitive set conjecture

Formalization target:

> J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, arXiv:2202.02384.

A set of integers `> 1` is **primitive** if no member divides another. Erdős (1935) proved
that `f(A) = ∑_{a ∈ A} 1/(a log a)` is uniformly bounded over all primitive sets `A`, and
later asked whether the supremum is attained by the primes. Lichtman proves that it is.

The goal statement is `ErdosPrimitive.erdos_primitive` in `ErdosPrimitive/Main.lean`:
`IsPrimitive A → erdosSum A ≤ erdosConstant`.

**Phase 0 contains no proofs.** This file has definitions only; every theorem lives in
`Main.lean` and is `sorry`. See `AUDIT.md` for what Mathlib does and does not supply, and
`STATUS.md` for the roadmap.

## Design decisions

Recorded inline so that future sessions need not relitigate them. Genuine open choices are
marked `-- DESIGN QUESTION:` for the maintainer; **none has been silently resolved**.

## References

* Lichtman, arXiv:2202.02384. Local LaTeX source (byte-identical to the arXiv e-print):
  `references/arxiv-2202.02384/EPSC15.tex`; structured outline: `references/paper_outline.md`.
  Citations below of the form "source line N" point into that `.tex`.
-/

open scoped ENNReal

namespace ErdosPrimitive

/-! ## Primitivity -/

/-- A set `A ⊆ ℕ` is **primitive** if every element is at least `2` and no element of `A`
divides another element of `A`.

This is the paper's `A ⊂ ℤ_{>1}` together with "no member in the set divides another"
(source line 110).

### Why the `2 ≤ a` clause?

The paper's sets live in `ℤ_{>1}`. In Lean the antichain clause *almost* implies this
already, which is worth recording precisely:

* if `1 ∈ A` then `1 ∣ b` for every `b ∈ A`, so `1 = b`; hence `A = {1}`;
* if `0 ∈ A` then `b ∣ 0` for every `b ∈ A`, so `b = 0`; hence `A = {0}`.

So the antichain clause alone admits exactly two extra sets, `{0}` and `{1}`, and both have
`erdosSum = 0` (see `erdosWeight` below). The `2 ≤ a` clause is therefore **not** needed for
soundness — the theorem is true either way — but it is needed for *faithfulness* to the
paper, and it keeps us from silently depending on Lean's junk values. Retaining it also lets
every downstream lemma assume `2 ≤ a` (hence `1 < a` and `0 < Real.log a`) for free.

### Binders

The `⦃a b⦄` strict-implicit binders mirror Mathlib's `Set.Pairwise`: `a` and `b` are inferred
from the membership arguments that follow, so `hA.2 ha hb hdvd : a = b` applies without
naming them. -/
def IsPrimitive (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 2 ≤ a) ∧ ∀ ⦃a b⦄, a ∈ A → b ∈ A → a ∣ b → a = b

/-! ## The Erdős weight and the sums -/

/-- The **Erdős weight** `f(n) = 1 / (n log n)`, valued in `ℝ≥0∞`.

### Why `ℝ≥0∞` (`ENNReal`) and not `ℝ`?

This is the single most consequential choice in the project.

1. **Summability is unconditional.** Every `ℝ≥0∞`-valued family is summable, so `∑'` always
   denotes the honest (possibly infinite) supremum of finite partial sums. In `ℝ`, `tsum` of
   a non-summable family is *junk* (`0`). That is actively dangerous here: the statement
   `erdosSum A ≤ erdosConstant` would be **vacuously true and content-free** for any `A`
   whose series diverges, since the left-hand side would silently collapse to `0`. Erdős's
   1935 theorem is precisely the assertion that the series does *not* diverge, so we must not
   phrase the goal in a way that presupposes it.
2. **Divergence is representable.** A divergent sum is `⊤`, and `⊤ ≤ erdosConstant` is false
   once `erdosConstant < ⊤`. So the `ℝ≥0∞` statement genuinely *implies* convergence: it is
   strictly stronger than the naive `ℝ` one, and it contains Erdős's boundedness theorem as a
   consequence rather than as a hypothesis.
3. **Monotonicity is free.** `A ⊆ B → erdosSum A ≤ erdosSum B` holds in `ℝ≥0∞` with no side
   conditions; in `ℝ` it needs `Summable`, which is exactly what we lack a priori. The proof
   sums densities over disjoint families constantly, so this matters.

The cost is coercion friction (`ENNReal.ofReal` / `ENNReal.toReal`) and truncated
subtraction. The paper's own arguments live in `ℝ`, so Phase 1 must build a clean
`ℝ≥0∞ ↔ ℝ` bridge. We therefore *also* state a real-valued corollary
(`Main.erdos_primitive_real`) as the user-facing form.

-- DESIGN QUESTION: confirm `ℝ≥0∞` is the primary statement and `ℝ`-with-`Summable` the
-- corollary, rather than the reverse. I recommend `ℝ≥0∞`-primary, for reason 1.

### Junk values at `n = 0, 1`

`ENNReal.ofReal` truncates negatives to `0`, so the actual values matter. In Lean
`Real.log 0 = 0` and `Real.log 1 = 0`, and `x / 0 = 0`, hence:

* `n = 0`: `(0 : ℝ) * Real.log 0 = 0`, so `1 / 0 = 0` and `erdosWeight 0 = 0`;
* `n = 1`: `(1 : ℝ) * Real.log 1 = 0`, so `1 / 0 = 0` and `erdosWeight 1 = 0`;
* `n ≥ 2`: `(n : ℝ) > 0` and `Real.log n > 0`, so the argument is **strictly positive** and
  `ENNReal.ofReal` does not truncate.

So for a natural `n` the argument of `ENNReal.ofReal` is never negative and the truncation is
never load-bearing. (Phase 1 should prove these three facts as `simp` lemmas; Phase 0 states
no lemmas at all, to keep the `sorry` surface confined to `Main.lean`.) -/
noncomputable def erdosWeight (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / ((n : ℝ) * Real.log n))

/-- The real-valued Erdős weight `f(n) = 1/(n log n) : ℝ`.

Introduced purely so the real-valued corollary reads like the mathematics. It is
definitionally the argument of the `ENNReal.ofReal` in `erdosWeight`, so
`erdosWeight n = ENNReal.ofReal (erdosWeightReal n)` holds by `rfl`.

-- DESIGN QUESTION: this helper is not in your spec; I added it only for legibility of the
-- `ℝ` corollary. The alternative is to write `(erdosWeight n).toReal` throughout, which drags
-- `toReal`/`ofReal` round-trip lemmas into every statement. Say the word and I will inline it. -/
noncomputable def erdosWeightReal (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.log n)

/-- `f(A) = ∑_{a ∈ A} 1/(a log a)`, an `ℝ≥0∞`-valued sum over the coercion-to-sort `↥A`.

-- DESIGN QUESTION: `∑' a : A, …` (over the subtype `↥A`) versus
-- `∑' n : ℕ, A.indicator erdosWeight n` (over `ℕ`, via an indicator). These agree by
-- `tsum_subtype`, and the subtype form is the more idiomatic Mathlib phrasing, so it is what
-- the spec asked for and what is used here. The indicator form is often *easier to
-- manipulate* (no subtype coercion when re-indexing). Phase 1 should prove the bridge lemma
-- immediately and then use whichever is locally convenient. -/
noncomputable def erdosSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' a : A, erdosWeight (a : ℕ)

/-- The **Erdős constant** `f(𝒫) = ∑_p 1/(p log p)`, the conjectured maximum of `erdosSum`.

The paper records `f(𝒫) = 1.6366…` (source line 129), attributing the high-precision value to
H. Cohen. `Nat.Primes` is Mathlib's subtype `{p : ℕ // p.Prime}`
(`Mathlib/Data/Nat/Prime/Defs.lean:443`).

-- DESIGN QUESTION: this sums over the subtype `Nat.Primes`, as specified. The main theorem
-- then compares `erdosSum A` (indexed by `↥A`, `A : Set ℕ`) with `erdosConstant` (indexed by
-- `Nat.Primes`) — two *different* index types. Phase 1 will want the bridge
-- `erdosConstant = erdosSum {p | Nat.Prime p}` to make the comparison homogeneous; it is
-- stated (sorried) as `Main.erdosConstant_eq_erdosSum_setOf_prime`. The alternative is to
-- *define* `erdosConstant := erdosSum {p | Nat.Prime p}` and derive the `Nat.Primes` form.
-- I kept your specified definition and added the bridge rather than silently redefining. -/
noncomputable def erdosConstant : ℝ≥0∞ :=
  ∑' p : Nat.Primes, erdosWeight (p : ℕ)

end ErdosPrimitive
