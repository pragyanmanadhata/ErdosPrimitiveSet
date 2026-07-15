/-
R1 · PART B — kernel cost probe for one certified `Real.log p` bound.

NOT part of the library. Nothing imports this; it lives under experiments/ and is compiled
standalone:

    lake env lean experiments/R1/LogCost.lean

WHAT THIS MEASURES
------------------
Feasibility of the verified-numerics strategy = π(T) × (cost of ONE kernel-clean log bound).
`r1.py` computes the first factor. This file measures the second, by actually proving rational
bounds on `Real.log 2` and `Real.log 9973` at two accuracy classes (~1e-6, ~1e-9), entirely
inside the kernel:

  * series lemmas   : `Real.sum_range_le_log_div`, `Real.log_div_le_sum_range_add`
                      (Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean:320, 342)
  * arithmetic      : `norm_num` over ℚ
  * NO `native_decide` anywhere. Axiom footprint must be exactly the standard three.

THE SERIES
----------
Both Mathlib lemmas bound `atanh x = ½·log((1+x)/(1−x))` by its Taylor sum, with an explicit
remainder `x^(2n+1)/(1−x²)`:

    ∑_{i<n} x^(2i+1)/(2i+1)  ≤  ½·log((1+x)/(1−x))  ≤  ∑_{i<n} x^(2i+1)/(2i+1) + x^(2n+1)/(1−x²)

To bound `log N`, solve `(1+x)/(1−x) = N`, i.e. `x = (N−1)/(N+1)`.

  * `log 2`    : x = 1/3.  x² = 1/9, so the remainder falls by 9× per term. Fast.
  * `log 9973` : x = 9972/9974 = 0.99979…  ⇒ **the direct series STALLS** (it would need
                 ~10⁴ terms). This is the whole reason argument reduction exists.

ARGUMENT REDUCTION (used for 9973; recorded per data point as the mission requires)
----------------------------------------------------------------------------------
    9973 = 2¹³ · (9973/8192),   8192 = 2¹³,   9973/8192 = 1.2174…
    log 9973 = 13·log 2 + log(9973/8192)
and for the residual, `x = (9973−8192)/(9973+8192) = 1781/18165 = 0.0980…` — small, so the
series converges fast (x² ≈ 0.0096, ~100× decay per term).

⚠️ **The cost lesson, and it is the important one.** The reduction multiplies the log-2 error by
`k = 13`. So a target of 1e-9 on `log 9973` demands ~1e-11 on `log 2` — i.e. **argument reduction
makes the BASE log the expensive one**, and the per-prime marginal cost is dominated by a shared,
amortisable `log 2`. See report.md.

SERIES PARAMETERS (computed exactly in r1.py's sibling scratch; remainders verified)
    log 2      n=7   ⇒ gap 1.57e-07     n=11  ⇒ gap 2.39e-11
    log 9973   n_log2=7,  n_y=6   ⇒ gap 2.04e-06
               n_log2=12, n_y=10  ⇒ gap 3.45e-11
-/
import Mathlib

set_option maxHeartbeats 4000000

open Real Finset

/-! ## Data point 1 — `log 2`, ~1e-6 (direct series, x = 1/3, n = 7) -/

#count_heartbeats in
theorem lc_log_two_gt_d6 : (0.693147 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 : ℝ) / 3) (by norm_num) (by norm_num) 7
  norm_num [Finset.sum_range_succ] at h
  linarith

#count_heartbeats in
theorem lc_log_two_lt_d6 : Real.log 2 < (0.693148 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 3) (by norm_num) (by norm_num) 7
  norm_num [Finset.sum_range_succ] at h
  linarith

/-! ## Data point 2 — `log 2`, ~1e-9 (direct series, x = 1/3, n = 11) -/

#count_heartbeats in
theorem lc_log_two_gt_d9 : (0.693147180 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 : ℝ) / 3) (by norm_num) (by norm_num) 11
  norm_num [Finset.sum_range_succ] at h
  linarith

#count_heartbeats in
theorem lc_log_two_lt_d9 : Real.log 2 < (0.693147181 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 3) (by norm_num) (by norm_num) 11
  norm_num [Finset.sum_range_succ] at h
  linarith

/-! ## Argument reduction for 9973 -/

/-- `log 9973 = 13 · log 2 + log (9973/8192)`, since `8192 = 2¹³`.
This is the step that makes 9973 tractable at all: the direct series has `x ≈ 0.9998`. -/
theorem lc_log_9973_reduce : Real.log 9973 = 13 * Real.log 2 + Real.log (9973 / 8192) := by
  have h : (9973 : ℝ) / 8192 = 9973 / 2 ^ 13 := by norm_num
  rw [h, Real.log_div (by norm_num) (by positivity), Real.log_pow]
  push_cast
  ring

/-! ## Data point 3 — `log 9973`, ~1e-6 (reduction; n_log2 = 7, n_y = 6) -/

#count_heartbeats in
theorem lc_log_9973_gt_d6 : (9.207636 : ℝ) < Real.log 9973 := by
  have h2 := Real.sum_range_le_log_div (x := (1 : ℝ) / 3) (by norm_num) (by norm_num) 7
  have hy := Real.sum_range_le_log_div (x := (1781 : ℝ) / 18165) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h2 hy
  rw [lc_log_9973_reduce]
  linarith

#count_heartbeats in
theorem lc_log_9973_lt_d6 : Real.log 9973 < (9.207639 : ℝ) := by
  have h2 := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 3) (by norm_num) (by norm_num) 7
  have hy := Real.log_div_le_sum_range_add (x := (1781 : ℝ) / 18165) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h2 hy
  rw [lc_log_9973_reduce]
  linarith

/-! ## Data point 4 — `log 9973`, ~1e-9 (reduction; n_log2 = 12, n_y = 10)

Note `n_log2` jumps 7 → 12 while `n_y` only goes 6 → 10: the `13 ×` amplification of the log-2
error is what drives the cost. -/

#count_heartbeats in
theorem lc_log_9973_gt_d9 : (9.207636720 : ℝ) < Real.log 9973 := by
  have h2 := Real.sum_range_le_log_div (x := (1 : ℝ) / 3) (by norm_num) (by norm_num) 12
  have hy := Real.sum_range_le_log_div (x := (1781 : ℝ) / 18165) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h2 hy
  rw [lc_log_9973_reduce]
  linarith

#count_heartbeats in
theorem lc_log_9973_lt_d9 : Real.log 9973 < (9.207636721 : ℝ) := by
  have h2 := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 3) (by norm_num) (by norm_num) 12
  have hy := Real.log_div_le_sum_range_add (x := (1781 : ℝ) / 18165) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h2 hy
  rw [lc_log_9973_reduce]
  linarith

/-! ## Axiom check — must be exactly `[propext, Classical.choice, Quot.sound]` -/

#print axioms lc_log_two_gt_d6
#print axioms lc_log_two_lt_d6
#print axioms lc_log_two_gt_d9
#print axioms lc_log_two_lt_d9
#print axioms lc_log_9973_gt_d6
#print axioms lc_log_9973_lt_d6
#print axioms lc_log_9973_gt_d9
#print axioms lc_log_9973_lt_d9
