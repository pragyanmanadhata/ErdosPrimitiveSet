-- Scaling probe: cost vs series length n. Not part of the library.
-- Isolates the ONE thing that grows with target precision: the length-n Taylor sum
-- that norm_num must evaluate over ℚ, and that the kernel must then re-check.
import Mathlib
set_option maxHeartbeats 4000000
open Finset
#count_heartbeats in
theorem s05 : (0.69 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1:ℝ)/3) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h; linarith
#count_heartbeats in
theorem s10 : (0.69 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1:ℝ)/3) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h; linarith
#count_heartbeats in
theorem s20 : (0.69 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1:ℝ)/3) (by norm_num) (by norm_num) 20
  norm_num [Finset.sum_range_succ] at h; linarith
#count_heartbeats in
theorem s40 : (0.69 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1:ℝ)/3) (by norm_num) (by norm_num) 40
  norm_num [Finset.sum_range_succ] at h; linarith
#count_heartbeats in
theorem s80 : (0.69 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1:ℝ)/3) (by norm_num) (by norm_num) 80
  norm_num [Finset.sum_range_succ] at h; linarith
