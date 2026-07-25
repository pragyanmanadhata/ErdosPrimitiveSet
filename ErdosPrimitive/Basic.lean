/-
Copyright (c) 2026 ErdosPrimitive contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
import ErdosPrimitive.Defs

/-!
# Foundational facts about `erdosWeight` and `erdosSum`

These are the first *proved* lemmas of the project (no `sorry`): the junk-value behaviour of
`erdosWeight` at `0, 1`, its strict positivity for `n ≥ 2`, finiteness, and monotonicity of
`erdosSum` under set inclusion. They are unblocked by the numerics (risk R3) and are needed
throughout.

All of these were spot-checked to compile during the Phase-0 audit; here they are stated and
proved for real. `scripts/check_axioms.sh` should continue to report only the three standard
axioms for anything built on this file.
-/

open scoped ENNReal

namespace ErdosPrimitive

/-! ## Junk values and the `ℝ≥0∞ ↔ ℝ` bridge -/

/-- `erdosWeight n = ENNReal.ofReal (erdosWeightReal n)`, definitionally. -/
theorem erdosWeight_eq_ofReal (n : ℕ) : erdosWeight n = ENNReal.ofReal (erdosWeightReal n) := rfl

/-- At `n = 0` the weight is `0`: `Real.log 0 = 0`, so the argument is `1 / 0 = 0`. -/
@[simp] theorem erdosWeight_zero : erdosWeight 0 = 0 := by
  simp [erdosWeight]

/-- At `n = 1` the weight is `0`: `Real.log 1 = 0`, so the argument is `1 / 0 = 0`. -/
@[simp] theorem erdosWeight_one : erdosWeight 1 = 0 := by
  simp [erdosWeight]

/-- The weight is never `⊤` (it is an `ENNReal.ofReal`). -/
@[simp] theorem erdosWeight_ne_top (n : ℕ) : erdosWeight n ≠ ⊤ := by
  rw [erdosWeight]; exact ENNReal.ofReal_ne_top

theorem erdosWeight_lt_top (n : ℕ) : erdosWeight n < ⊤ :=
  lt_top_iff_ne_top.mpr (erdosWeight_ne_top n)

/-- For `n ≥ 2`, the weight is strictly positive: both `n` and `Real.log n` are positive, so the
argument `1 / (n log n)` is a positive real and `ENNReal.ofReal` does not truncate it. -/
theorem erdosWeight_pos {n : ℕ} (hn : 2 ≤ n) : 0 < erdosWeight n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hn0 : (0 : ℝ) < n := by positivity
  rw [erdosWeight, ENNReal.ofReal_pos]
  exact one_div_pos.mpr (mul_pos hn0 hlog)

/-- The weight is `≠ 0` exactly for `n ≥ 2`. -/
theorem erdosWeight_ne_zero {n : ℕ} (hn : 2 ≤ n) : erdosWeight n ≠ 0 :=
  (erdosWeight_pos hn).ne'

/-! ## Monotonicity of the sum

The single most-used structural fact about `erdosSum`: it is monotone in the index set, with **no**
summability hypothesis (a payoff of the `ℝ≥0∞` design). This is what the main inequality
`erdosSum A ≤ erdosConstant` is ultimately an instance of, once `A` is compared to the primes. -/

/-- `A ⊆ B → erdosSum A ≤ erdosSum B`. -/
theorem erdosSum_mono {A B : Set ℕ} (h : A ⊆ B) : erdosSum A ≤ erdosSum B :=
  ENNReal.tsum_mono_subtype (fun n => erdosWeight n) h

/-- `erdosSum` is monotone as a function `Set ℕ → ℝ≥0∞`. -/
theorem monotone_erdosSum : Monotone erdosSum := fun _ _ h => erdosSum_mono h

/-- The empty set has zero Erdős sum. -/
@[simp] theorem erdosSum_empty : erdosSum (∅ : Set ℕ) = 0 := by
  simp [erdosSum]

/-- The weight vanishes exactly at `0` and `1`. -/
theorem erdosWeight_eq_zero_iff {n : ℕ} : erdosWeight n = 0 ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    exact (erdosWeight_pos (by omega : 2 ≤ n)).ne' h
  · intro h
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    exacts [erdosWeight_zero, erdosWeight_one]

/-! ## Countable additivity over a partition

The structural backbone of the paper's `f(A) = ∑_p f(A_p)`: `erdosSum` is countably additive over a
pairwise-disjoint indexed union. This holds with **no** summability side condition — the payoff of
`ℝ≥0∞` — and specialises (indexing by primes, `s p = {a ∈ A : p(a) = p}`) to the least-prime-factor
decomposition used throughout §2–§4. -/

/-- **Countable additivity.** For pairwise-disjoint `s : ι → Set ℕ`,
`erdosSum (⋃ i, s i) = ∑' i, erdosSum (s i)`. -/
theorem erdosSum_iUnion_of_disjoint {ι : Type*} {s : ι → Set ℕ}
    (h : Set.univ.PairwiseDisjoint s) :
    erdosSum (⋃ i, s i) = ∑' i, erdosSum (s i) := by
  unfold erdosSum
  exact ENNReal.tsum_biUnion (f := fun n => erdosWeight n) h

/-- **Least-prime-factor partition** (the paper's `f(A) = ∑_p f(A_p)`, §2). `erdosSum A` equals the
sum over `k` of `erdosSum` of the fibre `{a ∈ A : p(a) = k}` (least prime factor `p(a) = minFac a`).
Only prime `k` contribute — the fibres at other `k` contain no `a ≥ 2` — but the statement needs no
hypothesis on `A`, since it merely regroups `A` by `minFac`. -/
theorem erdosSum_eq_tsum_minFac (A : Set ℕ) :
    erdosSum A = ∑' k : ℕ, erdosSum {a ∈ A | Nat.minFac a = k} := by
  have hpart : A = ⋃ k, {a ∈ A | Nat.minFac a = k} := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨fun ha => ⟨Nat.minFac a, ha, rfl⟩, fun ⟨_, ha, _⟩ => ha⟩
  have hdisj : Set.univ.PairwiseDisjoint (fun k => {a ∈ A | Nat.minFac a = k}) := by
    intro k _ j _ hkj
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro a ⟨-, hak⟩ ⟨-, haj⟩
    exact hkj (hak.symm.trans haj)
  conv_lhs => rw [hpart]
  rw [erdosSum_iUnion_of_disjoint hdisj]

/-! ## Basic facts about primitive sets -/

/-- Every member of a primitive set is `≥ 2`. -/
theorem IsPrimitive.two_le {A : Set ℕ} (hA : IsPrimitive A) {a : ℕ} (ha : a ∈ A) : 2 ≤ a :=
  hA.1 a ha

/-- The antichain property: in a primitive set, `a ∣ b` forces `a = b`. -/
theorem IsPrimitive.eq_of_dvd {A : Set ℕ} (hA : IsPrimitive A) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ∣ b) : a = b :=
  hA.2 ha hb hab

/-- **In a primitive set containing `2`, every other element is odd.** (The `2 ∈ A` branch of the
main theorem rests on this: it forces every `a ≠ 2` to have odd, hence `> 2`, least prime factor.) -/
theorem IsPrimitive.not_two_dvd_of_ne_two {A : Set ℕ} (hA : IsPrimitive A) (h2 : 2 ∈ A)
    {a : ℕ} (ha : a ∈ A) (hne : a ≠ 2) : ¬ 2 ∣ a :=
  fun hdvd => hne (hA.eq_of_dvd h2 ha hdvd).symm

/-- In a primitive set containing `2`, the least-prime-factor fibre at `2` is exactly `{2}`
(everything else has odd, hence `> 2`, least prime factor). This makes the `2`-term of the
least-prime-factor partition `erdosSum {a ∈ A | p(a) = 2} = erdosSum {2}`. -/
theorem IsPrimitive.minFac_fiber_two {A : Set ℕ} (hA : IsPrimitive A) (h2 : 2 ∈ A) :
    {a ∈ A | Nat.minFac a = 2} = {2} := by
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨ha, hmf⟩ => ?_, fun h => ?_⟩
  · exact (hA.eq_of_dvd h2 ha (hmf ▸ Nat.minFac_dvd a)).symm
  · subst h; exact ⟨h2, Nat.minFac_two⟩

end ErdosPrimitive
