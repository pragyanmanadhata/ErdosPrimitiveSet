/-
Copyright (c) 2026 ErdosPrimitive contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
import Mathlib

/-!
# The `π/4` integral

Proposition 4.2 of Lichtman's proof turns a limit of Riemann–Stieltjes sums into the constant

  `∫₀¹ dv / (2 √v (1 + v)) = π/4`.

This file proves that integral. It is self-contained analysis, unblocked by the numerics (R3).

The antiderivative is `F(v) = arctan(√v)`: on `(0, ∞)`, `F'(v) = 1/(2√v(1+v))` by the chain rule
(`arctan'(√v) · (√v)' = (1/(1+v)) · (1/(2√v))`). `F` is continuous on `[0,1]`, so the fundamental
theorem of calculus (`integral_eq_sub_of_hasDerivAt_of_le`, which asks for the derivative only on the
*open* interval — the endpoint singularity at `0` is not an obstacle) gives
`∫₀¹ F' = F 1 − F 0 = arctan 1 − arctan 0 = π/4`.

The one nontrivial ingredient is that `F'` is interval-integrable despite the `1/(2√v)` singularity at
`0`; we dominate it by `v^(-1/2)`, integrable since `-1 < -1/2`.
-/

open Real MeasureTheory intervalIntegral Set

namespace ErdosPrimitive

/-- **The antiderivative.** On `(0, ∞)`, `arctan ∘ √` has derivative `1/(2√v(1+v))`. -/
theorem hasDerivAt_arctan_sqrt {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => Real.arctan (Real.sqrt v)) (1 / (2 * Real.sqrt v * (1 + v))) v := by
  have hsv : Real.sqrt v ≠ 0 := Real.sqrt_ne_zero'.mpr hv
  have h1v : (1 : ℝ) + v ≠ 0 := by positivity
  have h := (Real.hasDerivAt_arctan (Real.sqrt v)).comp v (Real.hasDerivAt_sqrt hv.ne')
  have heq : (1 : ℝ) / (2 * Real.sqrt v * (1 + v))
      = 1 / (1 + Real.sqrt v ^ 2) * (1 / (2 * Real.sqrt v)) := by
    rw [Real.sq_sqrt hv.le]; field_simp
  rw [heq]
  exact h

/-- `arctan ∘ √` is continuous on `[0,1]`. -/
theorem continuousOn_arctan_sqrt :
    ContinuousOn (fun v => Real.arctan (Real.sqrt v)) (Icc (0 : ℝ) 1) :=
  (Real.continuous_arctan.comp Real.continuous_sqrt).continuousOn

/-- The integrand is interval-integrable on `[0,1]`: near `0` it behaves like `1/(2√v)`, which is
integrable, since we may dominate it by `v^(-1/2)` (`-1 < -1/2`). -/
theorem intervalIntegrable_integrand :
    IntervalIntegrable (fun v => 1 / (2 * Real.sqrt v * (1 + v))) volume 0 1 := by
  have hg : IntervalIntegrable (fun v => v ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegrable_rpow' (by norm_num)
  refine hg.mono_fun' ?_ ?_
  · exact (measurable_const.div
      ((measurable_const.mul Real.continuous_sqrt.measurable).mul
        (measurable_const.add measurable_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    obtain ⟨hv0, _⟩ := hv
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
    have h1v : (0 : ℝ) < 1 + v := by linarith
    have hden : (0 : ℝ) < 2 * Real.sqrt v * (1 + v) :=
      mul_pos (mul_pos (by norm_num) hsv) h1v
    have hrpow : v ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt v := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hv0.le, inv_eq_one_div]
    rw [Real.norm_eq_abs, abs_of_nonneg (one_div_pos.mpr hden).le, hrpow]
    exact one_div_le_one_div_of_le hsv (by nlinarith [hsv, hv0, mul_pos hsv hv0])

/-- **The `π/4` integral** (Lichtman, Proposition 4.2). -/
theorem integral_arctan_sqrt_deriv :
    ∫ v in (0 : ℝ)..1, 1 / (2 * Real.sqrt v * (1 + v)) = Real.pi / 4 := by
  rw [integral_eq_sub_of_hasDerivAt_of_le (by norm_num) continuousOn_arctan_sqrt
      (fun v hv => hasDerivAt_arctan_sqrt hv.1) intervalIntegrable_integrand]
  rw [Real.sqrt_one, Real.sqrt_zero, Real.arctan_one, Real.arctan_zero, sub_zero]

end ErdosPrimitive
