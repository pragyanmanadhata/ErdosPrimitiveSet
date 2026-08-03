import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Max
open Finset
namespace Nat
variable {m n p : ℕ}

/-- The largest prime factor of `n`, or `0` when `n` has no prime factors, i.e. when `n ≤ 1`.
This is the largest-prime-factor counterpart of `Nat.minFac`, defined as the supremum of
`n.primeFactors`, so that the empty supremum yields `0`. -/
def maxPrimeFac (n : ℕ) : ℕ := n.primeFactors.sup id

@[simp] lemma maxPrimeFac_zero : maxPrimeFac 0 = 0 := by
  simp only [maxPrimeFac, primeFactors_zero, Finset.sup_empty, Nat.bot_eq_zero]

@[simp] lemma maxPrimeFac_one : maxPrimeFac 1 = 0 := by
  simp only [maxPrimeFac, primeFactors_one, Finset.sup_empty, Nat.bot_eq_zero]

lemma maxPrimeFac_mem (hn : 1 < n) : maxPrimeFac n ∈ n.primeFactors := by
  have h : n.primeFactors.Nonempty := nonempty_primeFactors.mpr hn
  have he : maxPrimeFac n = n.primeFactors.max' h := by
    show n.primeFactors.sup id = n.primeFactors.max' h
    rw [Finset.max'_eq_sup', Finset.sup'_eq_sup]
  rw [he]
  exact n.primeFactors.max'_mem h

lemma le_maxPrimeFac (h : p ∈ n.primeFactors) : p ≤ maxPrimeFac n := by
  simpa only [maxPrimeFac, id_eq] using Finset.le_sup (f := id) h

lemma maxPrimeFac_le (n : ℕ) : maxPrimeFac n ≤ n := by
  simp only [maxPrimeFac]
  exact Finset.sup_le fun _ hp => le_of_mem_primeFactors hp

lemma maxPrimeFac_eq_zero : maxPrimeFac n = 0 ↔ n = 0 ∨ n = 1 := by
  rw [← primeFactors_eq_empty]
  constructor
  · intro h
    by_contra hne
    replace hne := Finset.nonempty_iff_ne_empty.mpr hne
    exact (prime_of_mem_primeFactors (maxPrimeFac_mem (nonempty_primeFactors.mp hne))).pos.ne' h
  · intro h
    simp only [maxPrimeFac, h, Finset.sup_empty, Nat.bot_eq_zero]

lemma maxPrimeFac_dvd (hn : n ≠ 1) : maxPrimeFac n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact dvd_of_mem_primeFactors (maxPrimeFac_mem (by omega))

lemma maxPrimeFac_prime (hn : 1 < n) : (maxPrimeFac n).Prime :=
  prime_of_mem_primeFactors (maxPrimeFac_mem hn)

lemma two_le_maxPrimeFac (hn : 1 < n) : 2 ≤ maxPrimeFac n :=
  (maxPrimeFac_prime hn).two_le

@[simp] lemma Prime.maxPrimeFac_eq (hp : p.Prime) : maxPrimeFac p = p := by
  simp only [maxPrimeFac, hp.primeFactors, Finset.sup_singleton, id_eq]

lemma minFac_le_maxPrimeFac (hn : 1 < n) : minFac n ≤ maxPrimeFac n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  exact le_maxPrimeFac ((minFac_prime hn1).mem_primeFactors (minFac_dvd n) hn0)

/-- `maxPrimeFac` is monotone under divisibility: `m ∣ n` and `n ≠ 0` give
`maxPrimeFac m ≤ maxPrimeFac n`. -/
lemma maxPrimeFac_le_maxPrimeFac_of_dvd (hmn : m ∣ n) (hn : n ≠ 0) :
    maxPrimeFac m ≤ maxPrimeFac n := by
  simp only [maxPrimeFac]
  exact Finset.sup_mono (primeFactors_mono hmn hn)

end Nat

#print axioms Nat.maxPrimeFac
#print axioms Nat.maxPrimeFac_zero
#print axioms Nat.maxPrimeFac_one
#print axioms Nat.maxPrimeFac_mem
#print axioms Nat.le_maxPrimeFac
#print axioms Nat.maxPrimeFac_le
#print axioms Nat.maxPrimeFac_eq_zero
#print axioms Nat.maxPrimeFac_dvd
#print axioms Nat.maxPrimeFac_prime
#print axioms Nat.two_le_maxPrimeFac
#print axioms Nat.Prime.maxPrimeFac_eq
#print axioms Nat.minFac_le_maxPrimeFac
#print axioms Nat.maxPrimeFac_le_maxPrimeFac_of_dvd
