/-
Copyright (c) 2026 ErdosPrimitive contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
import ErdosPrimitive.Defs

/-!
# The Erdős primitive set conjecture — target statements

This file states the project's goal and its immediate corollaries.

**Every theorem in this file is `sorry`, by design.** These are the *only* sanctioned
`sorry`s in the project (`scripts/count_sorries.sh` enumerates them and asserts they all live
here). Phase 0 attempts no proofs: the mathematical content is catalogued in
`references/paper_outline.md` and the feasibility of each ingredient in `AUDIT.md`.

## How the paper assembles the main theorem (source §4, lines 586–592)

Lichtman's Theorem 1.2 splits on whether `2 ∈ A`:

* **`2 ∈ A`.** Primitivity then forbids any other even element, so
  `f(A) = f(2) + ∑_{p > 2} f(A_p) ≤ f(2) + ∑_{p > 2} f(p) = f(𝒫)`, using Theorem 1.3
  (*every odd prime is Erdős strong*, i.e. `b_q < 1` for odd `q`).
* **`2 ∉ A`.** Theorem 4.4 gives `f(A) < 1.60` (its proof yields `≤ 1.595`), and one
  concludes from `1.595 < f(𝒫) = 1.6366…`.

The second branch is why `erdosConstant_gt` below is **load-bearing** rather than decorative:
the main theorem is simply not provable without a certified *lower* bound `f(𝒫) > 1.60`. Per
`AUDIT.md` this is **not** reachable by naive partial summation — the tail of `f(𝒫)` decays
only like `1/log X`, so partial sums alone would need every prime up to roughly
`e²⁴ ≈ 2.6·10¹⁰`. A real proof needs a moderate partial sum *plus* an explicit Mertens-type
lower bound on the tail. Treat it as a milestone in its own right.

Note that the whole of the paper's §5 and §6 (L-primitive sets revisited, Davenport–Erdős
chains) and Theorem 1.5 are **off the critical path** for Theorem 1.2 — see the dependency
graph in `references/paper_outline.md`. That is a large scoping win.
-/

open scoped ENNReal

namespace ErdosPrimitive

/-! ## The main theorem -/

/-- **The Erdős primitive set conjecture** (Lichtman, arXiv:2202.02384, Theorem 1.2).

For every primitive set `A`, the Erdős sum `∑_{a ∈ A} 1/(a log a)` is at most its value on
the primes.

This `ℝ≥0∞` formulation is strictly stronger than the naive real one: combined with
`erdosConstant_lt_top` it also asserts `erdosSum A ≠ ⊤`, so it subsumes Erdős's 1935 theorem
that the series is uniformly bounded over primitive sets. See the discussion on `erdosWeight`
in `Defs.lean`. -/
theorem erdos_primitive (A : Set ℕ) (hA : IsPrimitive A) : erdosSum A ≤ erdosConstant := by
  sorry

/-! ## Side statements -/

/-- The Erdős constant is finite.

Required for `erdos_primitive` to have any content (were `erdosConstant = ⊤` the main
inequality would be vacuous), and for the real-valued corollary below. -/
theorem erdosConstant_lt_top : erdosConstant < ⊤ := by
  sorry

/-- Bridge between the two index types: `erdosConstant` is a sum over the subtype
`Nat.Primes`, whereas `erdosSum` is a sum over `↥A` for `A : Set ℕ`. The main theorem compares
the two, so we will want to see the Erdős constant as the `erdosSum` of the set of primes —
equivalently, that `𝒫` really is a competitor in the conjecture.

RESOLVED (Phase 0 audit): this is literally `rfl`. `Nat.Primes` is *definitionally*
`↥{p : ℕ | p.Prime}`, so the two index types are the same thing and the DESIGN QUESTION about
redefining `erdosConstant` is moot — the forms are interchangeable. Verified by compiling
`example : erdosConstant = erdosSum {p : ℕ | p.Prime} := rfl` against our pinned Mathlib.

It is left as `sorry` only because Phase 0 attempts no proofs; replace the `sorry` with `rfl` as
the first (free) win of Phase 1.

Caveat for later: `Nat.Primes` is a plain semireducible `def`, so unification through it is not
always automatic — Mathlib itself needs `set_option backward.isDefEq.respectTransparency false`
at `NumberTheory/SumPrimeReciprocals.lean:87`. If `rfl`/`exact` misbehaves, `show` or
`unfold Nat.Primes` is the escape hatch. -/
theorem erdosConstant_eq_erdosSum_setOf_prime :
    erdosConstant = erdosSum {p : ℕ | p.Prime} := by
  sorry

/-! ### Numeric bounds on `erdosConstant`

The paper records `f(𝒫) = ∑_p 1/(p log p) = 1.6366…` (source line 129), from a high-precision
computation of H. Cohen. We split this into two one-sided bounds, because their status could
hardly be more different:

* `erdosConstant_gt` (**`> 1.60`**) is **load-bearing** — the `2 ∉ A` branch of the main
  theorem consumes it — and it is the hard one. See the module docstring and `AUDIT.md`.
* `erdosConstant_lt` (**`< 1.637`**) is *not* used by the main theorem. It pins the constant
  and serves as a sanity check; it needs an explicit *upper* bound on the tail.

-- DESIGN QUESTION: the bounds are stated with exact rationals (`8/5`, `1637/1000`) rather
-- than decimal literals, to keep `norm_num` on solid ground. `8/5 = 1.6` is the weakest bound
-- that still suffices for the main theorem (which needs `> 1.595`); tightening it toward
-- `1.6366…` buys nothing mathematically but costs proof effort. Confirm `8/5` is the target. -/

/-- Lower bound `1.60 < f(𝒫)`. **Load-bearing**; see the module docstring. -/
theorem erdosConstant_gt : ENNReal.ofReal (8 / 5) < erdosConstant := by
  sorry

/-- Upper bound `f(𝒫) < 1.637`. Not used by the main theorem; pins the constant `1.6366…`. -/
theorem erdosConstant_lt : erdosConstant < ENNReal.ofReal (1637 / 1000) := by
  sorry

/-! ## Real-valued corollary

The user-facing form, in `ℝ`, with the `Summable` side conditions made explicit. This is the
shape a number theorist would recognise as "the Erdős primitive set conjecture". -/

/-- For a primitive set `A`, the real series `∑_{a ∈ A} 1/(a log a)` **converges**.

This is Erdős's 1935 theorem. In the `ℝ≥0∞` setting it is a *consequence* of
`erdos_primitive` together with `erdosConstant_lt_top`, rather than a prerequisite — which is
exactly the payoff of stating the main theorem in `ℝ≥0∞`. -/
theorem summable_erdosWeightReal_of_isPrimitive {A : Set ℕ} (hA : IsPrimitive A) :
    Summable fun a : A => erdosWeightReal (a : ℕ) := by
  sorry

/-- The primes' own series converges. -/
theorem summable_erdosWeightReal_primes :
    Summable fun p : Nat.Primes => erdosWeightReal (p : ℕ) := by
  sorry

/-- **The Erdős primitive set conjecture, real-valued form.**

For every primitive set `A`,  `∑_{a ∈ A} 1/(a log a) ≤ ∑_p 1/(p log p)`. -/
theorem erdos_primitive_real (A : Set ℕ) (hA : IsPrimitive A) :
    ∑' a : A, erdosWeightReal (a : ℕ) ≤ ∑' p : Nat.Primes, erdosWeightReal (p : ℕ) := by
  sorry

end ErdosPrimitive
