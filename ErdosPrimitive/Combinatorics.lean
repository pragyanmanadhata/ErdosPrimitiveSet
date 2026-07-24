/-
Copyright (c) 2026 ErdosPrimitive contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
import Mathlib

/-!
# Lemma 4.1 — an Abel-summation / "mass" rearrangement inequality

Lichtman's Lemma 4.1 (`EPSC15.tex`, §4, lines 492–507): for `c_0 ≥ c_1 ≥ ⋯ ≥ c_k ≥ 0` and
`0 = D_0 ≤ D_1 ≤ ⋯ ≤ D_k`, if `d_1,…,d_k ≥ 0` satisfy `∑_{j≤i} d_j ≤ D_i` for all `i ≤ k`, then

  `∑_{i≤k} c_i d_i ≤ ∑_{i≤k} c_i (D_i − D_{i−1})`.

This is pure algebra — no number theory — and is unblocked by the numerics (risk R3). It feeds
Proposition 4.2 (the `π/4` step), so it is stated in a reusable form.

We phrase it in terms of the partial sums directly: writing `s i = ∑_{j<i} d_j` (so `d_i` is the
increment `s(i+1) − s i`) and `D 0 = s 0 = 0`, the hypothesis `∑_{j≤i} d_j ≤ D_i` becomes
`s i ≤ D i`, and the conclusion is `∑_{i<n} c_i (s(i+1) − s i) ≤ ∑_{i<n} c_i (D(i+1) − D i)`.
This `range`-indexed form matches Mathlib's `Finset.range` and avoids `i−1` truncation.

-- DESIGN QUESTION: this partial-sum phrasing is equivalent to the paper's `d_i`/`D_i` statement
-- but is stated over `Finset.range n` rather than `1..k`. Downstream (Prop 4.2) will instantiate
-- `s i = d(L_{A^{(i)}})`-style partial densities. If the maintainer prefers the literal `d_i` form,
-- it is a one-line `s i := ∑ j ∈ range i, d j` wrapper.
-/

open Finset

namespace ErdosPrimitive

/-- **Abel summation identity** (the engine of Lemma 4.1). For `e` with `e 0 = 0`,
`∑_{i<n} c_i (e(i+1) − e i) = c n · e n − ∑_{i<n} (c(i+1) − c i) · e(i+1)`. Proved by induction;
uses only `Finset.sum_range_succ` and `ring`. -/
theorem abel_id (c e : ℕ → ℝ) (he0 : e 0 = 0) :
    ∀ n, ∑ i ∈ range n, c i * (e (i + 1) - e i)
      = c n * e n - ∑ i ∈ range n, (c (i + 1) - c i) * e (i + 1) := by
  intro n
  induction n with
  | zero => simp [he0]
  | succ k ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- **Lemma 4.1 (mass rearrangement).** With `c` antitone and nonnegative, `s 0 = D 0 = 0`, and
`s i ≤ D i` for every `i`, the `c`-weighted increments of `s` are dominated by those of `D`:

`∑_{i<n} c_i (s(i+1) − s i) ≤ ∑_{i<n} c_i (D(i+1) − D i)`.

(Here `s i = ∑_{j<i} d_j` are the partial sums of the paper's `d`, and `D` its majorant.) -/
theorem mass_lemma (c s D : ℕ → ℝ) (n : ℕ)
    (hc_anti : ∀ i, c (i + 1) ≤ c i) (hc_pos : ∀ i, 0 ≤ c i)
    (hs0 : s 0 = 0) (hD0 : D 0 = 0) (hle : ∀ i, s i ≤ D i) :
    ∑ i ∈ range n, c i * (s (i + 1) - s i) ≤ ∑ i ∈ range n, c i * (D (i + 1) - D i) := by
  -- e i = D i − s i is nonnegative with e 0 = 0.
  set e : ℕ → ℝ := fun i => D i - s i with he_def
  have he0 : e 0 = 0 := by simp only [he_def, hD0, hs0, sub_zero]
  have he_pos : ∀ i, 0 ≤ e i := fun i => sub_nonneg.mpr (hle i)
  -- The gap between the two sums is `∑ c_i (e(i+1) − e i)`.
  have hgap : (∑ i ∈ range n, c i * (D (i + 1) - D i))
      - ∑ i ∈ range n, c i * (s (i + 1) - s i)
      = ∑ i ∈ range n, c i * (e (i + 1) - e i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [he_def]; ring
  -- That gap is nonnegative, by Abel + the sign hypotheses.
  have hnn : 0 ≤ ∑ i ∈ range n, c i * (e (i + 1) - e i) := by
    rw [abel_id c e he0 n]
    have h1 : 0 ≤ c n * e n := mul_nonneg (hc_pos n) (he_pos n)
    have h2 : ∑ i ∈ range n, (c (i + 1) - c i) * e (i + 1) ≤ 0 :=
      Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc_anti i)) (he_pos (i + 1))
    linarith
  linarith [hgap, hnn]

end ErdosPrimitive
