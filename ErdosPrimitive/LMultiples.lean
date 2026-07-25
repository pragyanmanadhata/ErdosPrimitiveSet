/-
Copyright (c) 2026 ErdosPrimitive contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
import ErdosPrimitive.PrimeFactor

/-!
# L-multiples and the trichotomy (Lichtman §2)

The set of **L-multiples** of `a` (paper eq. (1.5)) is

  `L_a = { b·a : every prime dividing b is ≥ P(a) }`,

where `P(a)` is the largest prime factor (`maxPrimeFac`). This file defines `L_a` (`LMul`) and proves
**Lemma 2.1 (the trichotomy)**: for `a, a' ≥ 2`, if `L_a` and `L_{a'}` share a nonzero element then
`a ∈ L_{a'}` or `a' ∈ L_a`. It is elementary divisibility combinatorics — the first genuinely
mathematical result of the proof — and is unblocked by the numerics (risk R3).

The crux (`dvd_or_dvd_of_rough`): if `b·a = b'·a'` with `b` a `P(a)`-rough cofactor and `b'` a
`P(a')`-rough cofactor, then `b ∣ b'` or `b' ∣ b`. Proof: were neither true, comparing prime
valuations across `b·a = b'·a'` produces primes `u` (with `b` exceeding `b'` at `u`) and `w` (with
`b'` exceeding `b` at `w`); roughness forces `P(a) ≤ u ≤ P(a')` and `P(a') ≤ w ≤ P(a)`, so
`u = w = P(a) = P(a')`, and then `b` both exceeds and is exceeded by `b'` at that prime — absurd.
-/

open Finset

namespace ErdosPrimitive

/-- The set of **L-multiples** of `a`: numbers `b·a` whose cofactor `b` is `P(a)`-rough (every prime
dividing `b` is `≥ P(a)`). Note `a ∈ L_a` (take `b = 1`). -/
def LMul (a : ℕ) : Set ℕ :=
  {n | ∃ b, n = b * a ∧ ∀ p : ℕ, p.Prime → p ∣ b → maxPrimeFac a ≤ p}

theorem mem_LMul {a n : ℕ} :
    n ∈ LMul a ↔ ∃ b, n = b * a ∧ ∀ p : ℕ, p.Prime → p ∣ b → maxPrimeFac a ≤ p := Iff.rfl

/-- `a ∈ L_a` (the cofactor `b = 1` is vacuously rough). -/
theorem self_mem_LMul (a : ℕ) : a ∈ LMul a :=
  ⟨1, (one_mul a).symm, fun _p hp hpd => absurd (Nat.dvd_one.mp hpd) hp.ne_one⟩

/-- `P` is monotone under divisibility: `m ∣ n` with `n ≠ 0` gives `P(m) ≤ P(n)`. -/
theorem maxPrimeFac_le_of_dvd {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) :
    maxPrimeFac m ≤ maxPrimeFac n := by
  by_cases hm : 2 ≤ m
  · exact le_maxPrimeFac_of_prime_dvd (maxPrimeFac_prime hm) ((maxPrimeFac_dvd hm).trans hmn) hn
  · have h0 : maxPrimeFac m = 0 := by
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      exacts [maxPrimeFac_zero, maxPrimeFac_one]
    omega

/-- **`a ∈ L_{a'}` iff `L_a ⊆ L_{a'}`** (Lichtman, §2, line 299): membership of `a` in `L_{a'}` is
exactly containment of the whole L-multiple set. -/
theorem lmul_subset_iff {a a' : ℕ} (ha : 2 ≤ a) :
    LMul a ⊆ LMul a' ↔ a ∈ LMul a' := by
  constructor
  · intro h; exact h (self_mem_LMul a)
  · rintro ⟨c, hac, hcr⟩ n ⟨b, hnb, hbr⟩
    -- `a = c·a'`, so `a' ∣ a` and hence `P(a') ≤ P(a)`; then `b·c` is `P(a')`-rough
    have hPaa' : maxPrimeFac a' ≤ maxPrimeFac a :=
      maxPrimeFac_le_of_dvd ⟨c, by rw [hac]; ring⟩ (by omega)
    refine ⟨b * c, by rw [hnb, hac]; ring, fun p hp hpbc => ?_⟩
    rcases hp.dvd_mul.mp hpbc with hpb | hpc
    · exact hPaa'.trans (hbr p hp hpb)
    · exact hcr p hp hpc

/-- **The divisibility crux behind the trichotomy.** If `b·a = b'·a'` with `b` a `P(a)`-rough
cofactor and `b'` a `P(a')`-rough cofactor (all nonzero), then `b ∣ b'` or `b' ∣ b`. -/
theorem dvd_or_dvd_of_rough {a a' b b' : ℕ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (heq : b * a = b' * a')
    (hbr : ∀ p : ℕ, p.Prime → p ∣ b → maxPrimeFac a ≤ p)
    (hb'r : ∀ p : ℕ, p.Prime → p ∣ b' → maxPrimeFac a' ≤ p) :
    b ∣ b' ∨ b' ∣ b := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hbb', hb'b⟩ := hcon
  -- valuations of `b·a = b'·a'` agree prime-by-prime
  have hfeq : b.factorization + a.factorization = b'.factorization + a'.factorization := by
    have h := congrArg Nat.factorization heq
    rwa [Nat.factorization_mul hb ha, Nat.factorization_mul hb' ha'] at h
  -- a prime `u` where `b` beats `b'`
  have h1 : ¬ b.factorization ≤ b'.factorization := fun h =>
    hbb' ((Nat.factorization_le_iff_dvd hb hb').mp h)
  rw [Finsupp.le_def] at h1; push_neg at h1
  obtain ⟨u, hu⟩ := h1
  -- a prime `w` where `b'` beats `b`
  have h2 : ¬ b'.factorization ≤ b.factorization := fun h =>
    hb'b ((Nat.factorization_le_iff_dvd hb' hb).mp h)
  rw [Finsupp.le_def] at h2; push_neg at h2
  obtain ⟨w, hw⟩ := h2
  -- evaluate the valuation equation at `u` and `w`
  have hue : b.factorization u + a.factorization u = b'.factorization u + a'.factorization u := by
    have := DFunLike.congr_fun hfeq u; simpa [Finsupp.add_apply] using this
  have hwe : b.factorization w + a.factorization w = b'.factorization w + a'.factorization w := by
    have := DFunLike.congr_fun hfeq w; simpa [Finsupp.add_apply] using this
  -- `u` is a prime factor of `b` and of `a'`, so `P(a) ≤ u ≤ P(a')`
  have humemb : u ∈ b.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hupr : u.Prime := Nat.prime_of_mem_primeFactors humemb
  have hPau : maxPrimeFac a ≤ u := hbr u hupr (Nat.dvd_of_mem_primeFactors humemb)
  have humema' : u ∈ a'.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have huPa' : u ≤ maxPrimeFac a' :=
    le_maxPrimeFac_of_prime_dvd hupr (Nat.dvd_of_mem_primeFactors humema') ha'
  -- symmetrically `P(a') ≤ w ≤ P(a)`
  have hwmemb' : w ∈ b'.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hwpr : w.Prime := Nat.prime_of_mem_primeFactors hwmemb'
  have hPa'w : maxPrimeFac a' ≤ w := hb'r w hwpr (Nat.dvd_of_mem_primeFactors hwmemb')
  have hwmema : w ∈ a.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hwPa : w ≤ maxPrimeFac a :=
    le_maxPrimeFac_of_prime_dvd hwpr (Nat.dvd_of_mem_primeFactors hwmema) ha
  -- the chain `P(a) ≤ u ≤ P(a') ≤ w ≤ P(a)` forces `u = w`, contradicting the strict inequalities
  have huw : u = w := by omega
  rw [← huw] at hw
  omega

/-- **Lemma 2.1 (trichotomy).** For `a, a' ≥ 2`, if `L_a` and `L_{a'}` share a nonzero element then
`a ∈ L_{a'}` or `a' ∈ L_a`. -/
theorem trichotomy {a a' : ℕ} (ha : 2 ≤ a) (ha' : 2 ≤ a') {n : ℕ} (hn : n ≠ 0)
    (h : n ∈ LMul a) (h' : n ∈ LMul a') : a ∈ LMul a' ∨ a' ∈ LMul a := by
  obtain ⟨b, hnb, hbr⟩ := h
  obtain ⟨b', hnb', hb'r⟩ := h'
  have ha0 : a ≠ 0 := by omega
  have ha'0 : a' ≠ 0 := by omega
  have hb : b ≠ 0 := fun hb0 => hn (by rw [hnb, hb0, zero_mul])
  have hb' : b' ≠ 0 := fun hb0 => hn (by rw [hnb', hb0, zero_mul])
  have heq : b * a = b' * a' := by rw [← hnb, ← hnb']
  rcases dvd_or_dvd_of_rough ha0 ha'0 hb hb' heq hbr hb'r with ⟨c, hc⟩ | ⟨c, hc⟩
  · -- `b ∣ b'`, so `a = c·a' ∈ L_{a'}`
    refine Or.inl ⟨c, mul_left_cancel₀ hb ?_, ?_⟩
    · rw [heq, hc]; ring
    · exact fun p hp hpc => hb'r p hp (by rw [hc]; exact hpc.mul_left b)
  · -- `b' ∣ b`, so `a' = c·a ∈ L_a`
    refine Or.inr ⟨c, mul_left_cancel₀ hb' ?_, ?_⟩
    · rw [← heq, hc]; ring
    · exact fun p hp hpc => hbr p hp (by rw [hc]; exact hpc.mul_left b')

/-- **Set form of the trichotomy.** Two L-multiple sets sharing a nonzero element are nested:
`L_a ⊆ L_{a'}` or `L_{a'} ⊆ L_a`. -/
theorem lmul_subset_or_subset {a a' : ℕ} (ha : 2 ≤ a) (ha' : 2 ≤ a') {n : ℕ} (hn : n ≠ 0)
    (h : n ∈ LMul a) (h' : n ∈ LMul a') : LMul a ⊆ LMul a' ∨ LMul a' ⊆ LMul a := by
  rcases trichotomy ha ha' hn h h' with haa' | ha'a
  · exact Or.inl ((lmul_subset_iff ha).mpr haa')
  · exact Or.inr ((lmul_subset_iff ha').mpr ha'a)

/-- **Corollary 2.2.** If `a' ∉ L_a` and `a ∉ L_{a'}` (as when both belong to an L-primitive set),
then `L_a` and `L_{a'}` meet only possibly at `0`: every nonzero common element is impossible. -/
theorem lmul_inter_subset_zero {a a' : ℕ} (ha : 2 ≤ a) (ha' : 2 ≤ a')
    (hna : a' ∉ LMul a) (hna' : a ∉ LMul a') : LMul a ∩ LMul a' ⊆ {0} := by
  intro n hn
  by_contra hn0
  rw [Set.mem_singleton_iff] at hn0
  rcases trichotomy ha ha' hn0 hn.1 hn.2 with h | h
  · exact hna' h
  · exact hna h

/-- **L-divisibility is transitive**: if `a ∈ L_b` and `b ∈ L_c` (with `a, b ≥ 2`) then `a ∈ L_c`.
(`a ∈ L_b ↔ L_a ⊆ L_b`, so the containments chain and `a ∈ L_a ⊆ L_c`.) -/
theorem mem_LMul_trans {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a ∈ LMul b) (hbc : b ∈ LMul c) : a ∈ LMul c :=
  (((lmul_subset_iff ha).mpr hab).trans ((lmul_subset_iff hb).mpr hbc)) (self_mem_LMul a)

/-- A set `A ⊆ ℕ` is **L-primitive** if no member is an L-multiple of another: for distinct
`a, a' ∈ A`, `a' ∉ L_a`. Strictly weaker than primitive (Lichtman, Definition 1.6). -/
def IsLPrimitive (A : Set ℕ) : Prop :=
  ∀ ⦃a a' : ℕ⦄, a ∈ A → a' ∈ A → a ≠ a' → a' ∉ LMul a

/-- **Corollary 2.2 for L-primitive sets.** In an L-primitive set of integers `≥ 2`, the L-multiple
sets of distinct members meet only possibly at `0`. -/
theorem lmul_inter_subset_zero_of_isLPrimitive {A : Set ℕ} (hA2 : ∀ a ∈ A, 2 ≤ a)
    (hA : IsLPrimitive A) {a a' : ℕ} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') :
    LMul a ∩ LMul a' ⊆ {0} :=
  lmul_inter_subset_zero (hA2 a ha) (hA2 a' ha') (hA ha ha' hne) (hA ha' ha hne.symm)

end ErdosPrimitive
