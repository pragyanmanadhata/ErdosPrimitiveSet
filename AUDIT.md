# Dependency audit

This audit records the Phase-0 findings for Mathlib `v4.32.0`, commit
`81a5d257c8e410db227a6665ed08f64fea08e997`, with Lean `v4.32.0` (8,264 Lean source files).
Later vendoring corrections are recorded below. For current proof progress and the revised
numerical requirements, see [STATUS.md](STATUS.md) and [Experiment R2](experiments/R2/report.md).
R2 supersedes the early feasibility estimates and infrastructure priorities in §§0, 5–7.

Declaration references point into `.lake/packages/mathlib/Mathlib` unless stated otherwise.
EXISTS means a usable result was found; PARTIAL means the components need assembly; MISSING
means the audit found no suitable result. A text search alone cannot establish absence,
because Mathlib generates some declaration names. The evidence levels below distinguish
compiler checks from source inspection and estimates.

## Provenance and verification

The initial audit used parallel agent searches of the pinned tree, followed by independent
review and selected compiler probes. The results have three evidence levels:

Tier 1: compiler-checked.
Two probe files elaborated cleanly. Confirmed:
`tsum_subtype` · `ENNReal.summable` · `ENNReal.tsum_eq_iSup_sum` · `ENNReal.tsum_le_tsum` ·
`ENNReal.tsum_toReal_eq` · `ENNReal.tsum_mono_subtype` · `ENNReal.tsum_biUnion` ·
`ENNReal.tsum_fiberwise` · `ENNReal.summable_toReal` · `ENNReal.sum_le_tsum` · `lintegral_tsum` ·
`EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric` (and that the
look-alike `prod_primesBelow_geometric_eq_tsum_smoothNumbers` really does demand `Summable ⇑f`,
which is false for `1/n`; see §3) · `Nat.smoothNumbers` · `Nat.mem_smoothNumbers'` ·
`Nat.primesBelow` · `Nat.factoredNumbers` · `Nat.equivProdNatSmoothNumbers` · `Nat.minFac` ·
`Nat.primeFactors` · `Nat.factorization` · `ArithmeticFunction.cardFactors` ·
`Nat.ordProj_mul_ordCompl_eq_self` · `Nat.Primes` · `Nat.decidablePrime` · `primorial` (root namespace; `Nat.primorial` does not elaborate) · `bertrand_main_inequality` (root) ·
`Real.eulerMascheroniConstant` · `Real.exp_one_lt_d9` · `Real.abs_log_sub_add_sum_range_le` ·
`Real.log_two_gt_d9` · `Real.arctan_one` · `integral_one_div_one_add_sq` · `schnirelmannDensity`.

The probes also checked:

* `example : erdosConstant = erdosSum {p : ℕ | p.Prime} := rfl`: the identity is definitional.
* `erdosSum` monotonicity follows from `ENNReal.tsum_mono_subtype _ h`.
* The audited numerical bounds for γ are `one_half_lt_eulerMascheroniConstant`
  (`1/2 < γ`) and `eulerMascheroniConstant_lt_two_thirds` (`γ < 2/3`), plus `O(1/n)`-converging
  sequence bounds. These give `e^(1/2) < e^γ < e^(2/3)`, wider than the numerical work requires.

Tier 2: source-checked. Other entries with `file:line` references were inspected and
reviewed but not compiled individually. Review corrected several false MISSING entries,
the `Nat.primorial` namespace, and PNT+ results that were still blueprint stubs.

Tier 3: unverified claims and estimates.

- The `girving/interval` findings in §5b were not independently verified for this project.
  In particular, its toolchain and tactic implementation need checking before use.
- Kernel-step counts, proof sizes, digit counts, and effort estimates are planning
  judgments unless a measurement is explicitly cited.
- The proposed mechanical port of PNT+ was subsequently tested: `Mertens.lean` (2,501
  upstream lines) and `EulerMaclaurin.lean` build on `v4.32.0` after the three compatibility
  changes listed in §4b.

Two mistakes from the first pass are worth retaining:

- `EulerMascheroniBounds.lean` contained neither `sorry` nor a literal `native_decide`,
  but imported numerical results that use `native_decide` through `LogTables` and
  `LeanCert.Tactic.IntervalAuto`. Check the full axiom dependencies with `#print axioms`.
- `tsum_subtype` was incorrectly marked missing after a failed text search. It is generated
  by `@[to_additive]` from `tprod_subtype` and elaborates. Try a compiler probe before
  recording a declaration as absent.

## 0. Overview

1. The original numerical plan needs tighter bounds on `e^γ` than Mathlib's
   `1/2 < γ < 2/3` supplies. The `O(1/n)` sequence bounds are slow: the audit estimated
   that four digits would require `harmonic(10⁴)` with an approximately 4,300-digit
   denominator. PNT's sharper bounds depend on `native_decide` and were excluded.
   R1 later tested logarithm bounds from the atanh series; R2 identified the effective
   Mertens estimate as the earlier obstacle.
2. Direct kernel verification of the paper's `10⁸` odd primes was judged impractical.
   The original estimates are in §5c. R1 and R2 subsequently showed how a smaller cutoff
   could work, conditional on a sufficiently strong analytic bound.
3. All three Mertens theorems, including `E₂p.abs_le`, are vendored and axiom-checked.
   Their available constants are not sufficient for the routes examined in R2.
4. Mathlib supplies the ingredients for the `π/4` integral and Euler-product identity
   (3.7). The integral is now proved locally; `Nat.factoredNumbers` represents the prime
   factor restrictions in `C_a^v`.
5. The density argument still needs a representation choice. The audit found no suitable
   natural-density API; using the explicit products is a proposed alternative. The largest
   prime factor, also absent from the audited API, is now defined locally.

## 1. `tsum` over subtypes, `ENNReal`, `lintegral_tsum`

All in `Topology/Algebra/InfiniteSum/ENNReal.lean` unless stated. Namespace `ENNReal`, so most are
`protected` — write `ENNReal.foo`, not `foo`.

| Ingredient | Status | Declaration | File:line |
|---|---|---|---|
| Monotone in the index set | EXISTS | `ENNReal.tsum_mono_subtype (f : α → ℝ≥0∞) {s t : Set α} (h : s ⊆ t) : ∑' x : s, f x ≤ ∑' x : t, f x` | `…/ENNReal.lean:260` |
| Unconditional summability | EXISTS | `ENNReal.summable : Summable f` — *no hypotheses* | `…/ENNReal.lean:59` |
| Disjoint-union split | EXISTS | `ENNReal.tsum_biUnion {t : ι → Set α} (h : Set.univ.PairwiseDisjoint t) : ∑' x : ⋃ i, t i, f x = ∑' (i) (x : t i), f x` | `…/ENNReal.lean:93` |
| — set-indexed variant | EXISTS | `ENNReal.tsum_biUnion' (h : S.PairwiseDisjoint t) : ∑' x : ⋃ i ∈ S, t i, f x = ∑' (i : S), ∑' (x : t i), f x` | `…/ENNReal.lean:89` |
| — without disjointness | EXISTS | `ENNReal.tsum_iUnion_le_tsum : ∑' x : ⋃ i, t i, f x ≤ ∑' i, ∑' x : t i, f x` | `…/ENNReal.lean:264` |
| Sigma / Fubini | EXISTS | `ENNReal.tsum_sigma`, `ENNReal.tsum_sigma'`, `ENNReal.tsum_prod` | `…/ENNReal.lean:81, 85, 98` |
| Pointwise monotone | EXISTS | `ENNReal.tsum_le_tsum (h : ∀ a, f a ≤ g a)` | `…/ENNReal.lean:115` |
| Partial sums ≤ tsum | EXISTS | `ENNReal.sum_le_tsum (s : Finset α) : ∑ x ∈ s, f x ≤ ∑' x, f x` | `…/ENNReal.lean:118` |
| tsum as a sup | EXISTS | `ENNReal.tsum_eq_iSup_sum : ∑' a, f a = ⨆ s : Finset α, ∑ a ∈ s, f a` | `…/ENNReal.lean:71` |
| ℝ≥0∞ → ℝ bridge | EXISTS | `ENNReal.summable_toReal (hsum : ∑' x, f x ≠ ∞) : Summable fun x => (f x).toReal` | `…/ENNReal.lean:346` |
| `lintegral_tsum` | EXISTS | `MeasureTheory.lintegral_tsum [Countable β] (hf : ∀ i, AEMeasurable (f i) μ) : ∫⁻ a, ∑' i, f i a ∂μ = ∑' i, ∫⁻ a, f i a ∂μ` | `MeasureTheory/Integral/Lebesgue/Add.lean:360` |
| Fiberwise partition | EXISTS | `ENNReal.tsum_fiberwise (f : β → ℝ≥0∞) (g : β → γ) : ∑' x, ∑' b : g ⁻¹' {x}, f b = ∑' i, f i` — no disjointness hypothesis needed | `…/ENNReal.lean:322` |
| Subtype ↔ indicator | EXISTS | `tsum_subtype (s : Set β) (f : β → α) : ∑' x : s, f x = ∑' x, s.indicator f x` — no summability, no T2 | `Topology/Algebra/InfiniteSum/Basic.lean:589` |
| `Nat.Primes` | EXISTS | `def Nat.Primes := { p : ℕ // p.Prime } deriving DecidableEq` | `Data/Nat/Prime/Defs.lean:443` |
| `Countable Nat.Primes` | EXISTS | synthesizes via `Subtype.countable` — this is what `lintegral_tsum` needs | `Data/Countable/Defs.lean:89` |
| `Encodable Nat.Primes` | MISSING | `infer_instance` fails; use `Encodable.ofCountable _` | — |

The `ENNReal` API provides index-set monotonicity, summability, and disjoint-union and
fiberwise decompositions. Once `erdosConstant_lt_top` is proved,
`ENNReal.summable_toReal` supplies the summability needed for the real-valued corollary.

### The prime-index identity

`Nat.Primes` is *definitionally* `↥{p : ℕ | p.Prime}`. The following compiled against the pin and is now proved in `Main.lean`:
```lean
example : erdosConstant = erdosSum {p : ℕ | p.Prime} := rfl
```
The forms are definitionally interchangeable; no change of definition is needed for this identity. *(Caveat: `Nat.Primes` is a plain semireducible `def`, so
unification through it is not always automatic. Mathlib itself needs
`set_option backward.isDefEq.respectTransparency false` at `NumberTheory/SumPrimeReciprocals.lean:87`.
An explicit `show` or `unfold Nat.Primes` may be needed.)*

### Generated declarations

A source search for `theorem tsum_subtype` misses the declaration because `@[to_additive]`
generates it from a multiplicative result. The first audit pass marked it missing; a
compiled probe corrected that entry. The same precaution applies to other generated names.

### Values at zero and one (compiler-checked)

`Real.log 0 = 0` and `Real.log 1 = 0` (`Analysis/SpecialFunctions/Log/Basic.lean:102, 106`), and
`div_zero` gives `x / 0 = 0`, so `erdosWeight 0 = erdosWeight 1 = 0` exactly — the real number is
already `0` *before* `ENNReal.ofReal` is reached, so the negative-truncation never fires. `erdosWeight`
is never truncated and never `⊤`, at any `n`.

The lower bound `2 ≤ a` is needed for positivity, but not for the sum identities. The probes checked:

* `erdosSum (A ∪ {0, 1}) = erdosSum A` — so `0` and `1` contribute nothing, and *no* inequality
  between `erdosSum`s needs `2 ≤ a`;
* `2 ≤ n → 0 < erdosWeight n` — true, and false at `n = 0, 1`.

So keep `2 ≤ a` where a *strict lower bound* or `≠ 0` is required, and do not thread it through the
tsum-manipulation lemmas, none of which need it.

---

## 2. Integration — the `π/4` constant

| Ingredient | Status | Declaration | File:line |
|---|---|---|---|
| FTC with derivative only on the OPEN interval | EXISTS | `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hint : IntervalIntegrable f' volume a b) : ∫ y in a..b, f' y = f b - f a` | `MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean:1140` |
| Integrable singularity at 0 | EXISTS | `intervalIntegral.intervalIntegrable_rpow' {r : ℝ} (h : -1 < r) : IntervalIntegrable (fun x => x ^ r) volume a b` | `Analysis/SpecialFunctions/Integrability/Basic.lean:45` |
| `arctan 1 = π/4` | EXISTS | `Real.arctan_one` (`@[simp]`) | `Analysis/SpecialFunctions/Trigonometric/Arctan.lean:199` |
| `∫ 1/(1+x²)` | EXISTS | `integral_one_div_one_add_sq : ∫ x in a..b, 1/(1+x^2) = arctan b - arctan a` — root namespace | `Analysis/SpecialFunctions/Integrals/Basic.lean:342` |
| deriv of `arctan`, `sqrt` | EXISTS | `Real.hasDerivAt_arctan`, `Real.hasDerivAt_sqrt (hx : x ≠ 0)` | `.../ArctanDeriv.lean:79`; `Analysis/SpecialFunctions/Sqrt.lean:68` |
| adjacent-interval sum | EXISTS | `intervalIntegral.sum_integral_adjacent_intervals` | `.../IntervalIntegral/Basic.lean:1114` |
| monotone comparison | EXISTS | `intervalIntegral.integral_mono_on` | `.../IntervalIntegral/Basic.lean:1427` |
| `∫ x^r` | EXISTS | `integral_rpow` | `.../Integrals/Basic.lean:147` |
| improper on `[a,∞)` | EXISTS | `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto` | `MeasureTheory/Integral/IntegralEqImproper.lean:787` |
| Riemann / Riemann–Stieltjes sums | MISSING | no `riemannSum` declaration anywhere; no Riemann–Stieltjes theory at all | — |
| `∫_1^∞ a^{-t} dt = 1/(a log a)` | PARTIAL | assemblable from `Real.rpow_def_of_pos` + `MeasureTheory.integral_comp_mul_left_Ioi` + `integral_exp_neg_Ioi` | — |

The integral is now proved in `ErdosPrimitive/Integral.lean`. The original proof plan used
the following facts:

* The endpoint singularity does not require an improper-integral API. `∫ x in a..b` is a Bochner integral on `Ioc a b`, and
  `integral_eq_sub_of_hasDerivAt_of_le` demands the derivative only on the open `Ioo 0 1`. Since
  `F(v) = arctan(√v)` is continuous on `[0,1]` and differentiable on `(0,1)` with
  `F'(v) = 1/(2√v(1+v))`, FTC applies once interval integrability is proved; comparison with `v^(-1/2)` handles zero.
* *The substitution `v = u²` is unnecessary.* Use the antiderivative `arctan ∘ √` and finish with the
  `@[simp]` lemma `Real.arctan_one`. (`integral_one_div_one_add_sq` is not even needed on this route.)

Proposition 4.2 still needs the Riemann–Stieltjes limit, `Σ (√vᵢ − √vᵢ₋₁)/(1 + vᵢ₋₁) → π/4`,
for which the proposed proof uses a monotone sandwich: `integral_mono_on` per subinterval +
`integral_rpow` (`r = −1/2`) + `sum_integral_adjacent_intervals`, with a telescoping error bound
(`g(0) − g(1) = 1/2`) and max mesh `k^{−1/2} → 0`. This comparison argument remains to be formalized.

`∫_1^∞ a^{-t} dt` appears only in the paper's introduction, motivating a strategy that does *not*
work. It is not needed for Theorem 1.2.

---

## 3. Euler products, smooth/rough numbers, prime-factor API

| Ingredient | Status | Declaration | File:line |
|---|---|---|---|
| Prime factors in an interval (`C_a^v`) | EXISTS | `Nat.factoredNumbers (s : Finset ℕ) : Set ℕ := {m \| m ≠ 0 ∧ ∀ p ∈ primeFactorsList m, p ∈ s}` | `NumberTheory/SmoothNumbers.lean:45` |
| The Euler-product identity, eq. (3.7) | EXISTS | `EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric {f : ℕ →* F} (h : ∀ {p}, p.Prime → ‖f p‖ < 1) (s : Finset ℕ) : Summable (fun m : factoredNumbers s ↦ ‖f m‖) ∧ HasSum (fun m : factoredNumbers s ↦ f m) (∏ p ∈ s with p.Prime, (1 - f p)⁻¹)` | `NumberTheory/EulerProduct/Basic.lean:297` |
| Smooth numbers | EXISTS | `Nat.smoothNumbers` + ~25 lemmas | `NumberTheory/SmoothNumbers.lean:240` |
| Euler product, general | EXISTS | `EulerProduct.eulerProduct_hasProd`, `…_completely_multiplicative_hasProd`, `riemannZeta_eulerProduct` | `NumberTheory/EulerProduct/{Basic,DirichletLSeries}.lean` |
| Least prime factor `p(a)` | EXISTS (full API) | `Nat.minFac`, `.minFac_prime`, `.minFac_dvd`, `.minFac_le`, `.minFac_le_of_dvd`, `.minFac_pos` | `Data/Nat/Prime/Defs.lean:218, 290, 287, 310, 300, 305` |
| Largest prime factor `P(a)` | MISSING | zero hits for `maxPrimeFac` / `largestPrimeFactor` / `primeFactors.max` across all 8264 files | — |
| `Nat.primeFactors` | EXISTS | `Nat.primeFactors : ℕ → Finset ℕ`, `Nat.nonempty_primeFactors : n.primeFactors.Nonempty ↔ 1 < n` | `Data/Nat/PrimeFin.lean:35, 88` |
| `Nat.factorization` | EXISTS | `Nat.factorization : ℕ → (ℕ →₀ ℕ)`, `Nat.support_factorization` | `Data/Nat/Factorization/Defs.lean:50, 56` |
| `ordProj` / `ordCompl` | EXISTS — camelCase | notation `ordProj[p] n`, `ordCompl[p] n` — `ord_proj` / `ord_compl` do NOT exist in v4.32.0 | `Data/Nat/Factorization/Defs.lean:291, 294` |
| `Nat.primesBelow` | EXISTS | `Nat.primesBelow`, `Nat.primesLE` | `NumberTheory/PrimeCounting.lean:129, 132` |
| `Ω(n)` | EXISTS | `ArithmeticFunction.cardFactors` (notation `Ω`) | `NumberTheory/ArithmeticFunction/Misc.lean:259` |
| Natural / asymptotic density | MISSING | only `schnirelmannDensity` (an *infimum*, not a limit — no finite additivity) | `Combinatorics/Schnirelmann.lean:55` |
| Erdős–Sárközy smooth bound | MISSING | no estimate on `Σ_{Ω(n)=k, P(n)≤y} 1/n` | — |

### The Euler-product summability hypothesis

Do not use `EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers`
(`EulerProduct/Basic.lean:316`), despite its convenient shape. Its hypothesis is `Summable f` — i.e.
summability of `f` over all of ℕ — which for `f n = 1/n` is the harmonic series and is false.
The lemma at :297 takes the weaker, true hypothesis `‖f p‖ < 1` and is the one that applies.

### Building `P(a)`

`Nat.primeFactors` supports a definition using `Finset.max'` or `Finset.sup`:
```lean
def maxPrimeFac (n : ℕ) : ℕ := n.primeFactors.sup id   -- total; junk value 0 at n ∈ {0,1}
```
`Finset.le_max'` / `max'_le` / `max'_mem` + `Nat.nonempty_primeFactors` yield `P(a).Prime`, `P(a) ∣ a`,
and maximality. The planned API includes (`P(ab) = max (P a) (P b)`, interaction with
`minFac`, monotonicity under divisibility). The local `PrimeFactor.lean` now provides the basic API. Note `a* = a/P(a)` is a *plain division* — not
`ordCompl`, which strips the whole prime power.

### Natural density — the structural gap

Mathlib says so itself, twice: `Combinatorics/Schnirelmann.lean:40` (*"TODO: Define … the natural
density"*) and `MeasureTheory/Function/Intersectivity.lean:103` (*"once we have a natural density
API"*). The paper uses `d(L_a) = (1/a)∏_{p<P(a)}(1−1/p)` and, critically, finite additivity of `d`
over disjoint unions. Building a general density API (as a `Filter.Tendsto`) plus its additivity is
a separate development. The proposed alternative uses the explicit product formula. The `L_a` have an *explicit* density given by a closed
product, and every use in §2–§4 is of the form "these sets are disjoint, so their densities add, and
the total is ≤ 1". The proposed approach combines direct inequalities for the explicit products with
`ENNReal.tsum_biUnion` (§1). Those inequalities still need proofs; sum additivity alone is
not a density argument. The choice remains open even though `LMul` is already defined.

---

## 4. Mertens' theorems and explicit prime bounds

### 4a. Results in the pinned Mathlib

| Result | Status | Note |
|---|---|---|
| Mertens 1st / 2nd / 3rd | MISSING | `rg -i mertens` over all 8264 files returns one hit: a TODO about the *Dedekind–Mertens lemma* (`RingTheory/Polynomial/ContentIdeal.lean:38`), an unrelated algebra result. |
| `Σ_{p≤x} 1/p` asymptotic | MISSING | Mathlib knows divergence only: `not_summable_one_div_on_primes` (`NumberTheory/SumPrimeReciprocals.lean:68`), `Nat.Primes.not_summable_one_div` (`:89`). No rate, no Meissel–Mertens constant. |
| Rosser–Schoenfeld Thm 7 | MISSING | — |
| Prime Number Theorem | MISSING | only prerequisites (`LSeries/Nonvanishing.lean`). |
| `e^γ` numerically | PARTIAL | `Real.eulerMascheroniConstant` (`NumberTheory/Harmonic/EulerMascheroni.lean:128`) exists, but the *only* bounds are `Real.one_half_lt_eulerMascheroniConstant` (`:167`) and `Real.eulerMascheroniConstant_lt_two_thirds` (`:171`). `1/2 < γ < 2/3` ⇒ `e^(1/2) < e^γ < e^(2/3)`; we need `1.7810724…`. The `O(1/n)` sandwich (`:156, :161`) cannot realistically be pushed past ~4 digits. |
| Chebyshev θ, ψ | EXISTS | `Chebyshev.theta`, `Chebyshev.psi`, `theta_le_log4_mul_x` (`:195`), `psi_ge'` (`:487`), `pi_le_log4_mul_div` (`:850`) — `NumberTheory/Chebyshev.lean`, 882 lines, 0 sorries. Explicit but only Chebyshev-grade (`log 4 ≈ 1.386` vs the truth `1`), far too crude for RS. |
| Bertrand | EXISTS | `Nat.exists_prime_lt_and_le_two_mul` — `NumberTheory/Bertrand.lean:222` |
| Abel summation | EXISTS | `sum_mul_eq_sub_sub_integral_mul` — `NumberTheory/AbelSummation.lean:129` |

*(Provenance note: `Chebyshev.lean:60` records that parts were upstreamed from PrimeNumberTheoremAnd.
This audit refers only to the pinned Mathlib revision.)*

### 4b. PrimeNumberTheoremAnd: vendored Mertens results

The maintainer approved copying the Apache-2.0 source. The Mertens files now build on
`v4.32.0` and pass the axiom checks. The proposed `e^γ` bounds were excluded after an
import audit found dependencies outside the allowed axiom set. This corrects the original
Phase-0 recommendation.

Repo: `github.com/AlexKontorovich/PrimeNumberTheoremAnd`, HEAD `6739793` (2026-07-11).
Vendoring is reproducible via `scripts/vendor_pnt.py`; see `ErdosPrimitive/Vendor/PNT/README.md`.

| Property | Finding |
|---|---|
| LICENSE | Apache-2.0. License and attribution retained. |
| Toolchain | `leanprover/lean4:v4.31.0` — one release behind us. Plus 4 extra deps (`LeanArchitect`, `checkdecls`, `leancert`, `PrimeCert`). |
| As a Lake dependency | NO — Lake needs an exact toolchain match; it would force a downgrade. |
| As a source to copy | YES — done, for Mertens. NO — for the `e^γ` bounds (see below). |

#### Axiom-checked vendored results

The four selected declarations in `scripts/check_axioms.sh` report exactly
`[propext, Classical.choice, Quot.sound]`, with neither `sorryAx` nor `Lean.ofReduceBool`.
CI rejects unexpected axiom dependencies. While `--allow-sorry` is enabled, a `sorryAx`
dependency is reported as a warning, including for vendored results.

| Result | Declaration (namespace `Mertens`) | Upstream line |
|---|---|---|
| Mertens 1st (prime form) | `Mertens.sum_log_prime_div_eq` | `IEANTN/Mertens.lean:624` |
| Mertens 2nd (prime form) | `Mertens.sum_prime_div_eq` | `:2064` |
| Mertens 2nd, explicit error | `Mertens.E₂p.abs_le (hx : 2 ≤ x) : \|E₂p x\| ≤ (log 4 + 6 + E₁) / log x` | `:2120` |
| Mertens 3rd | `Mertens.E₃.bound''` | `:2466` |
| Mertens 3rd, `1/log²` error | `Mertens.E₃.bound'''` | `:2479` |

`IEANTN/Mertens.lean` (2501 lines) has a PNT-internal import closure of exactly two files —
itself and `EulerMaclaurin.lean` — plus Mathlib and the strippable `Architect` blueprint DSL. It
does not touch LeanCert. The selected Mertens results therefore avoid the numerical dependencies discussed below.

#### Excluded numerical bounds

The Phase-0 entry described `EulerMascheroniBounds.lean` as a 495-line, Mathlib-only file
that could supply the required bounds directly. The dependency claim was wrong: its
logarithm bounds use LeanCert. The file cannot be used unchanged under this project's
axiom requirements.

The dependency chain, traced in the actual source:

```
EulerMascheroniBounds.lean   (hγ_lo : 0.577215 ≤ γ,  hγ_hi : γ ≤ 0.577216)
  └─ imports PrimeNumberTheoremAnd.IEANTN.LogTables      -- a table of `log p` bounds
       └─ imports LeanCert.Tactic.IntervalAuto           -- NOT Mathlib
            └─ every `log p` bound is proved `by interval_decide`
                 └─ `interval_decide` discharges its Bool certificate with `native_decide`
                    (LeanCert/Tactic/IntervalAuto/PointIneq.lean:99, 296, 350 —
                     there is NO kernel-`decide` fallback)
                      └─ introduces the axiom `Lean.ofReduceBool`
```

`Lean.ofReduceBool` is outside the permitted axiom set. Results using `hγ_lo` or `hγ_hi`
would inherit that dependency, so the bounds were excluded. Precise bounds on `e^γ`
remain unfinished.

LeanCert uses a different trust model: the soundness proofs are checked, but these
certificate calculations are evaluated natively. This project requires kernel evaluation.
The separate claims about `girving/interval` remain unverified here.

One possible replacement follows the Euler–Maclaurin sequences `γ₁`, `γ₂`, `γ₃`, truncated
at `n = 16`, and replaces the leaf logarithm bounds with proofs using
`Real.sum_range_le_log_div` and `Real.log_div_le_sum_range_add`
(`Analysis/SpecialFunctions/Log/Deriv.lean:320, 342`). Their geometric convergence leaves
rational arithmetic that `norm_num` can discharge. R1 tested this method; R2 puts further
work on it after the effective Mertens estimate.

#### Still upstream, not taken

| Result | Status | Where |
|---|---|---|
| Medium PNT | PROVED | `MediumPNT.lean:3710` |
| RS-a / RS-b (as Dusart 5.9a/5.9b) | `sorry` | `IEANTN/Dusart.lean:705, 716` |

PNT's bounds `M ∈ [−3.85, 9.14]` are too wide for direct numerical use
(the recorded numerical value is `0.26150`). The constant cancels in the tail identity; see §6.

### 4c. Bounds used in the paper

The paper's *only* explicit-prime-bound citation is Rosser–Schoenfeld 1962, Theorem 7, in two forms:

> (RS-a) `∏_{p<x} p/(p−1) < e^γ log(2x)` for all real `x > 1`.
> (RS-b) `1 − 1/(2(log x)²) ≤ μ_x ≤ 1 + 1/(2(log x)²)`, lower for `x > 285`, upper for `x > 1`.

The audit found neither bound proved in Mathlib; the corresponding PNT statements use
`sorry`. Formalizing a sufficiently effective prime-counting estimate is substantial work.
The original audit considered using `E₂p.abs_le` instead; R2 evaluates that proposal and
finds its constants insufficient for the routes examined. The prime-sum tail identity
in §6 remains useful, but it does not by itself solve the product-bound problem.

## 5. Numerical verification

### 5a. What exists

| Ingredient | Status | Declaration | File:line |
|---|---|---|---|
| `norm_num` proves primality | EXISTS | `Mathlib.Meta.NormNum.evalNatPrime` | `Tactic/NormNum/Prime.lean:181` |
| `norm_num` primality ceiling | ~25 bits, documented | *"For numbers larger than 25 bits, the primality proof … is thousands of levels deep, and the Lean kernel seems to raise a stack overflow"* | `Tactic/NormNum/Prime.lean:22–25` |
| π to 20 dp | EXISTS | `Real.pi_gt_d6` / `pi_lt_d6`, `Real.pi_gt_d20` / `pi_lt_d20`; tactics `pi_lower_bound` / `pi_upper_bound` | `Analysis/Real/Pi/Bounds.lean:178, 184, 190, 206, 104, 117` |
| `e` to 9 dp | EXISTS | `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9` | `Analysis/Complex/ExponentialBounds.lean:35, 38` |
| `log 2`, `log 3`, `log 5` | EXISTS | `Real.log_two_gt_d9` / `_lt_d9`, `log_three_gt_d9`, `log_five_gt_d9` | `Analysis/Complex/ExponentialBounds.lean:83, 86, 101, 121` |
| `log 7` … `log 199` | MISSING | — | — |
| atanh machinery to derive any `log p` | EXISTS | `Real.sum_range_le_log_div`, `Real.log_div_le_sum_range_add` — geometric convergence; docstring says *"particularly useful for explicit estimates of logarithms"* | `Analysis/SpecialFunctions/Log/Deriv.lean:320, 342` |
| `norm_num` extension for `Real.log`/`exp`/`π` | MISSING | no `NormNumExt` in Mathlib mentions any of them | — |
| `native_decide`'s axiom | — | `axiom Lean.ofReduceBool (a b : Bool) (h : reduceBool a = b) : a = b` | `<toolchain>/src/lean/Init/Core.lean:2437` |

Note: the old names `Real.pi_gt_3141592` / `pi_lt_3141593` / `pi_gt_314` do not exist in
v4.32.0 (zero occurrences, no deprecated aliases). Use the `_d6` / `_d20` names above. The π bounds
file also moved to `Analysis/Real/Pi/Bounds.lean`.

### 5b. Interval arithmetic: unverified `girving/interval` notes

The following are retained from the initial audit. They were not independently verified
or compiled for this project; check the source and toolchain before relying on them.

| Property | Finding |
|---|---|
| License | Apache-2.0 |
| Toolchain | `leanprover/lean4:v4.27.0-rc1` — five releases behind us, pinned against Mathlib `master`. Last commit 2026-01-21. Will not build against our pin. |
| Core axiom-clean? | Yes, and it *ships a regression test proving it*: `test/axioms.lean:25–28` asserts `#print axioms without_native_decide` = `[propext, Classical.choice, Quot.sound]` over a function using `exp, log, sin, cos, ^, *, /, ⁻¹`. |
| The `interval` tactic? | Uses `native_decide`. `Interval/Tactic/Interval.lean:20` — *"Warning: We use `native_decide`, so you must trust the compiler"* — and closes goals with it at `:139`. |
| Verdict | Not usable as-is. The *possible* path is: fork, port 4.27 → 4.32, and swap `native_decide` for kernel `decide` (the soundness theorems are already clean). Whether kernel `decide` on their 64+64-bit software floats is fast enough is untested — validate on a toy goal before committing. Helps V2–V5; no help at all for V1. |

`native_decide` introduces `Lean.ofReduceBool`. Its use therefore appears in the axiom
footprint of dependent results and is excluded by the project requirements.

### 5c. Cost estimates for the original V1 range

The initial audit judged direct kernel verification of `μ_p < 1` over the first `10⁸`
odd primes (up to about `2·10⁹`) impractical. Its three planning estimates were:

1. Primality. `norm_num`'s per-prime proof term at 31 bits is ~22,360 levels deep — *past* the
   documented ~25-bit stack-overflow ceiling. And there is no verified sieve in Mathlib. Times 10⁸.
2. Exact rational products. `∏_{p<2·10⁹}(1 − 1/p)` in lowest terms has a denominator of
   size `e^{θ(2·10⁹)} ≈ e^{2·10⁹}` — roughly 8.7·10⁸ decimal digits.
3. Interval replay. 10⁸ iterations × (interval multiply + a `log p` to ~10⁻¹² via ~20–30 atanh
   terms) ≈ 10¹⁰–10¹² kernel reduction steps, a multi-terabyte proof term. The kernel has no fast
   path; a "certificate" it must replay step-by-step is not a shortcut.

These estimates motivated reducing the verification cutoff. The paper uses V1 to obtain
`M := M_{2·10⁹} = 1 + 1/(2 log(2·10⁹)²)`. The question was how far the cutoff could fall
before the final bound became too weak. R1 explored that trade-off; R2 corrected the
endpoint and constant calculations. Use R2's requirements rather than the original
comparison with the uncertified decimal `1.6366`.

## 6. The lower bound `f(𝒫) > 1.60`

The planned `2 ∉ A` branch needs a certified lower bound `f(𝒫) > 1.60`.
Using the numerical value `1.6366` and the approximation `tail ≈ 1/log X` suggests that
a direct partial sum would require `log X > 27.3`, or `X > 7·10¹¹` (about `3·10¹⁰` primes).
Clearing the stronger paper estimate `1.595` would instead suggest `X > e²⁴ ≈ 2.6·10¹⁰`.
These are heuristic cost estimates, not certified cutoffs. They motivate combining a
moderate partial sum with an analytic tail bound.

### Cancellation of the Meissel–Mertens constant

Write `A(t) = Σ_{p≤t} 1/p = log log t + M + E(t)`. Abel summation against `1/log t`, letting `Y → ∞`,
gives
```
Σ_{p>X} 1/(p log p)  =  −A(X)/log X  +  ∫_X^∞ A(t)/(t log²t) dt
```
and because `∫_X^∞ (log log t + M)/(t log²t) dt = (log log X + M + 1)/log X` exactly (substitute
`u = log t`), the `log log X` and the `M` terms cancel identically:

> `Σ_{p>X} 1/(p log p) = (1 − E(X))/log X + ∫_X^∞ E(t)/(t log²t) dt`

Since `M` cancels, the tail argument needs an explicit bound on `E(t)`, not a precise
numerical value of `M`. The vendored result supplies such a bound, though its coefficient
is large.

### Two routes

| | Input | Required `X` | Primes to sum |
|---|---|---|---|
| Route A — current bound | PNT's `E₂p.abs_le`, error `O(1/log x)`, explicit `C ≈ 9.003` | `X ≈ 2.2·10⁸` | ~12.1 million |
| Route B — sharper error bound | sharpen Mertens 2nd to error `O(1/log²x)` | `X ≈ 10⁴` | 1229 |

Route B is conditional on a sharper effective bound. `Mertens.E₂p.eq` shows where the
`1/log x` loss enters through the bounded `E₁p` term. A sufficiently effective prime-counting
estimate could improve it, but an asymptotic statement such as PNT's `RS_prime.pnt` does
not provide the needed constant. The estimate of 1,229 prime terms is conditional on
that missing input; R2 explains why the available routes do not supply it.

## 7. Original audit summary

| # | Ingredient | Status |
|---|---|---|
| 1 | tsum over subtypes, `ENNReal` API, disjoint-union split | EXISTS  |
| 2 | `lintegral_tsum` | EXISTS |
| 3 | `ℝ≥0∞ → ℝ` bridge (`Summable`) | EXISTS |
| 4 | `π/4` integral (interval + singularity) | EXISTS — now proved locally |
| 5 | Riemann–Stieltjes sum convergence | MISSING — elementary but manual |
| 6 | `∫_1^∞ a^{-s} ds` | PARTIAL — not needed for Theorem 1.2 |
| 7 | Euler products; `C_a^v` as `factoredNumbers`; eq. (3.7) | EXISTS  |
| 8 | Smooth numbers | EXISTS |
| 9 | `Nat.minFac` (least prime factor) | EXISTS |
| 10 | Largest prime factor `P(a)` | MISSING — now defined locally |
| 11 | Natural density | MISSING — structural; recommend routing around it |
| 12 | Mertens (Mathlib) | MISSING entirely |
| 13 | Mertens (PNT, Apache-2.0) | VENDORED & AXIOM-CLEAN — `ErdosPrimitive/Vendor/PNT/Mertens.lean`, builds green on v4.32.0 |
| 14 | `e^γ` to 4+ dp | MISSING. Mathlib gives only `e^(1/2) < e^γ < e^(2/3)`; PNT's bounds are dependent on `native_decide` and were rejected. We must prove this ourselves. |
| 15 | Explicit prime bounds (RS Thm 7) | MISSING in Mathlib and `sorry` in PNT |
| 16 | `log p` for `p ≥ 7` | MISSING as lemmas; atanh machinery exists — R1 tests the proof method; further work depends on R3. |
| 17 | Interval arithmetic (`girving/interval`) | UNVERIFIED — see §5b |
| 18 | V1 (10⁸ primes) | Direct verification judged impractical; see R2 for smaller cutoffs |
| 19 | `f(𝒫) > 1.60` | `M` cancels; the 1229-prime estimate requires a stronger effective bound |
| 20 | Erdős–Sárközy smooth bound (Thm 1.5 only) | MISSING — *off the critical path* |

### Infrastructure priorities

Mertens vendoring is complete. The original next steps were a reusable `Real.log p` tactic
and precise `e^γ` bounds, using the atanh series and an Euler–Maclaurin argument. R1 tested
the logarithm method and suggested that an `e^γ` interval of width `1e-3` could suffice,
rather than the initial six-decimal target `γ ∈ [0.577215, 0.577216]`.

R2 changed the order of work: a sufficiently strong effective Mertens or prime-counting
estimate is needed before further numerical engineering. See `STATUS.md` for the current
priorities.

The Apache-2.0 copy was approved. Work using Mathlib alone needs no additional dependency
approval; any new package or further vendoring still does.
