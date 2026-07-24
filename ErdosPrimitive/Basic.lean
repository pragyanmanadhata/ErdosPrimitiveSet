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

end ErdosPrimitive
