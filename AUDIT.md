# Dependency audit — Phase 0

**Pinned tree audited:** Mathlib **`v4.32.0`** (commit `81a5d257c8e410db227a6665ed08f64fea08e997`),
Lean `leanprover/lean4:v4.32.0`. 8264 `.lean` files.

**Method.** Every declaration below was found by grepping the *pinned source tree on disk*
(`.lake/packages/mathlib/Mathlib`), not from memory. Names are quoted with `file:line`. Where a
name commonly assumed to exist does **not** exist in this version, that is stated explicitly —
those are the expensive mistakes. Anything marked MISSING was searched for and not found.

**Reading the verdicts.** EXISTS = usable as-is. PARTIAL = the pieces are there, the assembly is
ours. MISSING = we build it or we route around it.

---

## ⚠️ Provenance and what is machine-verified

This audit was produced by parallel agents grepping the pinned tree, then re-checked by adversarial
verifiers, then **spot-verified by me with the compiler.** Treat the three tiers differently:

**Tier 1 — MACHINE-VERIFIED (I compiled these against pinned Mathlib; they are facts).**
Two probe files elaborated cleanly. Confirmed:
`tsum_subtype` · `ENNReal.summable` · `ENNReal.tsum_eq_iSup_sum` · `ENNReal.tsum_le_tsum` ·
`ENNReal.tsum_toReal_eq` · `ENNReal.tsum_mono_subtype` · `ENNReal.tsum_biUnion` ·
`ENNReal.tsum_fiberwise` · `ENNReal.summable_toReal` · `ENNReal.sum_le_tsum` · `lintegral_tsum` ·
`EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric` (**and that the
look-alike `prod_primesBelow_geometric_eq_tsum_smoothNumbers` really does demand `Summable ⇑f`,
which is false for `1/n` — the trap in §3 is real**) · `Nat.smoothNumbers` · `Nat.mem_smoothNumbers'` ·
`Nat.primesBelow` · `Nat.factoredNumbers` · `Nat.equivProdNatSmoothNumbers` · `Nat.minFac` ·
`Nat.primeFactors` · `Nat.factorization` · `ArithmeticFunction.cardFactors` ·
`Nat.ordProj_mul_ordCompl_eq_self` · `Nat.Primes` · `Nat.decidablePrime` · `primorial` **(root, NOT
`Nat.primorial` — that does not elaborate)** · `bertrand_main_inequality` **(root)** ·
`Real.eulerMascheroniConstant` · `Real.exp_one_lt_d9` · `Real.abs_log_sub_add_sum_range_le` ·
`Real.log_two_gt_d9` · `Real.arctan_one` · `integral_one_div_one_add_sq` · `schnirelmannDensity`.

Also machine-verified:
* **`example : erdosConstant = erdosSum {p : ℕ | p.Prime} := rfl` COMPILES.** The index-type bridge is
  definitional.
* **`erdosSum` monotonicity is a one-liner:** `ENNReal.tsum_mono_subtype _ h`. The `ℝ≥0∞` design choice
  is vindicated by the compiler, not by argument.
* **The γ bound claim is TRUE.** Pinned Mathlib contains *only* `one_half_lt_eulerMascheroniConstant`
  (`1/2 < γ`) and `eulerMascheroniConstant_lt_two_thirds` (`γ < 2/3`), plus `O(1/n)`-converging
  sequence bounds. So `e^γ ∈ (1.649, 1.948)` against a true `1.781…`. Risk R2 below is real.

**Tier 2 — GREP-VERIFIED, adversarially re-checked, but NOT compiled.** Everything else with a
`file:line`. High confidence; the verifiers found and corrected real errors (false `MISSING`s, the
`Nat.primorial` name, PNT+ files that are unproved blueprint stubs).

**Tier 3 — ASSERTED, NOT VERIFIED. Do not act on these without checking.**
* Anything about **`girving/interval`** — Lean version, `native_decide` usage. **Marked UNVERIFIED
  throughout.** (Note the *analogous* claim about LeanCert has since been **verified true**: its
  `interval_decide` really does call `native_decide`. That raises, not lowers, the prior that
  `girving/interval`'s tactic does too — but it is still unchecked.)
* The **cost/feasibility estimates** (kernel-step counts, digit counts, "XL", "a day not a week").
  These are informed engineering judgement, not measurements.
* ~~The claim that PNT+ files "port mechanically"~~ — **RESOLVED, and it was true.** `Mertens.lean`
  (2501 lines) + `EulerMaclaurin.lean` now build green on v4.32.0 after exactly three mechanical
  fixes (de-blueprinting; deleting a section Mathlib had absorbed; one `gcongr` drift). See §4b.

> **Second methodological warning: "sorry-free" ≠ "axiom-clean".** The Phase-0 audit checked PNT's
> files for `sorry` and for a literal `native_decide`, found neither, and called them clean. Both
> checks passed **and the conclusion was still wrong** — `EulerMascheroniBounds.lean` reaches
> `native_decide` *through two levels of import* (`LogTables` → `LeanCert.Tactic.IntervalAuto`).
> **Only `#print axioms` settles this.** Grepping a file tells you nothing about its dependency
> closure.

> **Methodological warning that cost us a wrong verdict.** *Grep proves existence; it cannot prove
> absence.* Mathlib generates many names via `@[to_additive]`, so the additive name **never appears
> in source**. `rg "theorem tsum_subtype"` returns **nothing**, yet `tsum_subtype` exists and
> elaborates. The first pass recorded it MISSING and was wrong. **Before writing MISSING anywhere,
> try to elaborate the name in a probe file.**

---

## 0. Executive summary — the five things that matter

1. 🔴 **`e^γ` is the binding constraint, and it blocks *everything* numeric.** Mathlib bounds the
   Euler–Mascheroni constant only by `1/2 < γ < 2/3`, giving `e^γ ∈ (1.6487, 1.9477)` against a true
   value of `1.7810724…`. Since `μ_x := e^γ log x ∏_{p<x}(1−1/p)` carries an `e^γ`, *every* numeric
   step of the paper (V1–V5) is currently unprovable — including the ones that look trivial, like
   "compute `μ_q` to 4 s.f. for the 46 primes below 199". Mathlib's own sharpening machinery
   converges at `O(1/n)`, so 4 digits needs `harmonic(10⁴)` as an exact rational (~4300-digit
   denominator) and 10 digits is hopeless. ~~PrimeNumberTheoremAnd solves this outright.~~
   **CORRECTED: it does not.** PNT's `γ` bounds rest on LeanCert's `interval_decide`, which uses
   **`native_decide`** and is therefore unusable for us. `e^γ` is still open, and the way through is
   to build a kernel-clean `log p` tactic on Mathlib's atanh series. See §4b and §7.
2. 🔴 **V1 — `μ_p < 1` for the first 10⁸ odd primes — is not achievable, at all, without
   `native_decide`.** Three independent walls: `norm_num`'s primality proofs hit a *documented*
   ~25-bit kernel stack-overflow ceiling and our primes run to `2·10⁹` (≈31 bits); the exact
   rational `∏_{p<2·10⁹}(1−1/p)` has a denominator of roughly **8.7·10⁸ decimal digits**; and an
   interval-arithmetic replay is 10¹⁰–10¹² kernel reduction steps. This is off by six to nine orders
   of magnitude, not by a tuning factor. **The mathematics must be restructured** so the finite range
   drops to ~10⁴–10⁵. This is the project's #1 risk and it should be attacked before anything else.
3. 🟢/🔴 **PrimeNumberTheoremAnd: Mertens is VENDORED (✅ done); its `e^γ` bounds are REJECTED.**
   All three Mertens theorems — including the explicit error bound `E₂p.abs_le` — are now in
   `ErdosPrimitive/Vendor/PNT/`, building green on v4.32.0 and **machine-verified axiom-clean**
   (`[propext, Classical.choice, Quot.sound]`). But PNT's `γ`-to-six-decimals **cannot be used**: it
   depends on LeanCert's `interval_decide`, which discharges its certificates with **`native_decide`**
   (⇒ the `Lean.ofReduceBool` axiom). **This corrects a Phase-0 error in this very document** — see
   §4b. Net: Mertens ✅, `e^γ` ❌ still open.
4. 🟢 **Two things that looked hard are easy.** The `π/4` integral is ~15–30 lines (the endpoint
   singularity is a non-issue), and the paper's key Euler-product identity (eq. 3.7) is *already a
   Mathlib lemma*, with `Nat.factoredNumbers` expressing `C_a^v` (prime factors in an interval) with
   no new definitions.
5. 🔴 **Natural density does not exist in Mathlib**, and neither does the largest prime factor. The
   density gap is *structural* — the proof leans on finite additivity of `d` over disjoint unions —
   and it drives the architecture. **Decide early whether to build a density API or to restructure
   around explicit products.** (Recommendation: restructure. See §7.)

---

## 1. `tsum` over subtypes, `ENNReal`, `lintegral_tsum`

All in `Topology/Algebra/InfiniteSum/ENNReal.lean` unless stated. Namespace `ENNReal`, so most are
`protected` — write `ENNReal.foo`, not `foo`.

| Ingredient | Status | Declaration | File:line |
|---|---|---|---|
| **Monotone in the index set** ⭐ | **EXISTS** | `ENNReal.tsum_mono_subtype (f : α → ℝ≥0∞) {s t : Set α} (h : s ⊆ t) : ∑' x : s, f x ≤ ∑' x : t, f x` | `…/ENNReal.lean:260` |
| **Unconditional summability** ⭐ | **EXISTS** | `ENNReal.summable : Summable f` — *no hypotheses* | `…/ENNReal.lean:59` |
| **Disjoint-union split** ⭐ | **EXISTS** | `ENNReal.tsum_biUnion {t : ι → Set α} (h : Set.univ.PairwiseDisjoint t) : ∑' x : ⋃ i, t i, f x = ∑' (i) (x : t i), f x` | `…/ENNReal.lean:93` |
| — set-indexed variant | EXISTS | `ENNReal.tsum_biUnion' (h : S.PairwiseDisjoint t) : ∑' x : ⋃ i ∈ S, t i, f x = ∑' (i : S), ∑' (x : t i), f x` | `…/ENNReal.lean:89` |
| — without disjointness | EXISTS | `ENNReal.tsum_iUnion_le_tsum : ∑' x : ⋃ i, t i, f x ≤ ∑' i, ∑' x : t i, f x` | `…/ENNReal.lean:264` |
| Sigma / Fubini | EXISTS | `ENNReal.tsum_sigma`, `ENNReal.tsum_sigma'`, `ENNReal.tsum_prod` | `…/ENNReal.lean:81, 85, 98` |
| Pointwise monotone | EXISTS | `ENNReal.tsum_le_tsum (h : ∀ a, f a ≤ g a)` | `…/ENNReal.lean:115` |
| Partial sums ≤ tsum | EXISTS | `ENNReal.sum_le_tsum (s : Finset α) : ∑ x ∈ s, f x ≤ ∑' x, f x` | `…/ENNReal.lean:118` |
| tsum as a sup | EXISTS | `ENNReal.tsum_eq_iSup_sum : ∑' a, f a = ⨆ s : Finset α, ∑ a ∈ s, f a` | `…/ENNReal.lean:71` |
| **ℝ≥0∞ → ℝ bridge** ⭐ | **EXISTS** | `ENNReal.summable_toReal (hsum : ∑' x, f x ≠ ∞) : Summable fun x => (f x).toReal` | `…/ENNReal.lean:346` |
| `lintegral_tsum` | EXISTS | `MeasureTheory.lintegral_tsum [Countable β] (hf : ∀ i, AEMeasurable (f i) μ) : ∫⁻ a, ∑' i, f i a ∂μ = ∑' i, ∫⁻ a, f i a ∂μ` | `MeasureTheory/Integral/Lebesgue/Add.lean:360` |
| **Fiberwise partition** ⭐ | **EXISTS** | `ENNReal.tsum_fiberwise (f : β → ℝ≥0∞) (g : β → γ) : ∑' x, ∑' b : g ⁻¹' {x}, f b = ∑' i, f i` — **no disjointness hypothesis needed** | `…/ENNReal.lean:322` |
| **Subtype ↔ indicator** | **EXISTS** | `tsum_subtype (s : Set β) (f : β → α) : ∑' x : s, f x = ∑' x, s.indicator f x` — no summability, no T2 | `Topology/Algebra/InfiniteSum/Basic.lean:589` |
| `Nat.Primes` | EXISTS | `def Nat.Primes := { p : ℕ // p.Prime } deriving DecidableEq` | `Data/Nat/Prime/Defs.lean:443` |
| `Countable Nat.Primes` | EXISTS | synthesizes via `Subtype.countable` — this is what `lintegral_tsum` needs | `Data/Countable/Defs.lean:89` |
| `Encodable Nat.Primes` | **MISSING** | `infer_instance` fails; use `Encodable.ofCountable _` | — |

**Verdict: the `ℝ≥0∞` design choice pays off immediately.** The lemmas the main theorem needs most —
monotonicity in the index set, unconditional summability, and the disjoint-union / fiberwise split
(which *is* the paper's `f(A) = Σ_p f(A_p)`) — all exist with **no side conditions**.
`ENNReal.summable_toReal` then hands us the real-valued corollary for free once `erdosConstant_lt_top`
is proved.

### ⭐ `erdosConstant_eq_erdosSum_setOf_prime` is `rfl`

`Nat.Primes` is *definitionally* `↥{p : ℕ | p.Prime}`. Machine-verified by compiling against our
pinned Mathlib:
```lean
example : erdosConstant = erdosSum {p : ℕ | p.Prime} := rfl   -- ✓ compiles
```
So the bridge stub is trivial, and the `DESIGN QUESTION` about redefining `erdosConstant` is moot —
the two forms are interchangeable. *(Caveat: `Nat.Primes` is a plain semireducible `def`, so
unification through it is not always automatic. Mathlib itself needs
`set_option backward.isDefEq.respectTransparency false` at `NumberTheory/SumPrimeReciprocals.lean:87`.
Expect occasional friction; `show` / `unfold Nat.Primes` is the escape hatch.)*

### ⚠️ Methodological warning — grep alone is not sufficient

I initially recorded `tsum_subtype` as **NOT FOUND**, because `rg "theorem tsum_subtype"` returns
**nothing**. That was wrong. All the `tsum_*` set/subtype lemmas are **generated by `@[to_additive]`**
from multiplicative `tprod_*` originals, so their names never appear literally in the source. The
error was caught only by *compiling* a probe file. **Corollary for future sessions: grep proves
existence, but it cannot prove absence. Before recording anything as MISSING, try to elaborate it.**

### Junk values (machine-verified)

`Real.log 0 = 0` and `Real.log 1 = 0` (`Analysis/SpecialFunctions/Log/Basic.lean:102, 106`), and
`div_zero` gives `x / 0 = 0`, so **`erdosWeight 0 = erdosWeight 1 = 0` exactly** — the real number is
already `0` *before* `ENNReal.ofReal` is reached, so the negative-truncation never fires. `erdosWeight`
is never truncated and never `⊤`, at any `n`.

**Is `2 ≤ a` load-bearing? Only for positivity.** Verified by compilation:
* `erdosSum (A ∪ {0, 1}) = erdosSum A` — so `0` and `1` contribute nothing, and *no* inequality
  between `erdosSum`s needs `2 ≤ a`;
* `2 ≤ n → 0 < erdosWeight n` — true, and **false at `n = 0, 1`**.

So keep `2 ≤ a` where a *strict lower bound* or `≠ 0` is required, and do **not** thread it through the
tsum-manipulation lemmas, none of which need it.

---

## 2. Integration — the `π/4` constant

| Ingredient | Status | Declaration | File:line |
|---|---|---|---|
| **FTC with derivative only on the OPEN interval** ⭐ | **EXISTS** | `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hint : IntervalIntegrable f' volume a b) : ∫ y in a..b, f' y = f b - f a` | `MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean:1140` |
| Integrable singularity at 0 | EXISTS | `intervalIntegral.intervalIntegrable_rpow' {r : ℝ} (h : -1 < r) : IntervalIntegrable (fun x => x ^ r) volume a b` | `Analysis/SpecialFunctions/Integrability/Basic.lean:45` |
| `arctan 1 = π/4` | EXISTS | `Real.arctan_one` (`@[simp]`) | `Analysis/SpecialFunctions/Trigonometric/Arctan.lean:199` |
| `∫ 1/(1+x²)` | EXISTS | `integral_one_div_one_add_sq : ∫ x in a..b, 1/(1+x^2) = arctan b - arctan a` — **root namespace** | `Analysis/SpecialFunctions/Integrals/Basic.lean:342` |
| deriv of `arctan`, `sqrt` | EXISTS | `Real.hasDerivAt_arctan`, `Real.hasDerivAt_sqrt (hx : x ≠ 0)` | `.../ArctanDeriv.lean:79`; `Analysis/SpecialFunctions/Sqrt.lean:68` |
| adjacent-interval sum | EXISTS | `intervalIntegral.sum_integral_adjacent_intervals` | `.../IntervalIntegral/Basic.lean:1114` |
| monotone comparison | EXISTS | `intervalIntegral.integral_mono_on` | `.../IntervalIntegral/Basic.lean:1427` |
| `∫ x^r` | EXISTS | `integral_rpow` | `.../Integrals/Basic.lean:147` |
| improper on `[a,∞)` | EXISTS | `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto` | `MeasureTheory/Integral/IntegralEqImproper.lean:787` |
| **Riemann / Riemann–Stieltjes sums** | **MISSING** | no `riemannSum` declaration anywhere; no Riemann–Stieltjes theory at all | — |
| `∫_1^∞ a^{-t} dt = 1/(a log a)` | PARTIAL | assemblable from `Real.rpow_def_of_pos` + `MeasureTheory.integral_comp_mul_left_Ioi` + `integral_exp_neg_Ioi` | — |

**Verdict: `π/4` is EASY — roughly 15–30 lines — and easier than expected.** Two assumptions in the
plan were wrong:

* *The endpoint singularity is free.* `∫ x in a..b` is a Bochner integral on `Ioc a b`, and
  `integral_eq_sub_of_hasDerivAt_of_le` demands the derivative only on the **open** `Ioo 0 1`. Since
  `F(v) = arctan(√v)` is continuous on `[0,1]` and differentiable on `(0,1)` with
  `F'(v) = 1/(2√v(1+v))`, FTC applies directly. No improper-integral machinery is involved.
* *The substitution `v = u²` is unnecessary.* Use the antiderivative `arctan ∘ √` and finish with the
  `@[simp]` lemma `Real.arctan_one`. (`integral_one_div_one_add_sq` is not even needed on this route.)

**The real cost in Proposition 4.2 is the Riemann–Stieltjes limit**, `Σ (√vᵢ − √vᵢ₋₁)/(1 + vᵢ₋₁) → π/4`,
which Mathlib cannot help with. The route is a monotone sandwich: `integral_mono_on` per subinterval +
`integral_rpow` (`r = −1/2`) + `sum_integral_adjacent_intervals`, with a telescoping error bound
(`g(0) − g(1) = 1/2`) and max mesh `k^{−1/2} → 0`. Elementary, but not free.

`∫_1^∞ a^{-t} dt` appears **only in the paper's introduction**, motivating a strategy that does *not*
work. It is **not load-bearing** and can be omitted from the formalization entirely.

---

## 3. Euler products, smooth/rough numbers, prime-factor API

| Ingredient | Status | Declaration | File:line |
|---|---|---|---|
| **Prime factors in an interval (`C_a^v`)** ⭐ | **EXISTS** | `Nat.factoredNumbers (s : Finset ℕ) : Set ℕ := {m \| m ≠ 0 ∧ ∀ p ∈ primeFactorsList m, p ∈ s}` | `NumberTheory/SmoothNumbers.lean:45` |
| **The Euler-product identity, eq. (3.7)** ⭐ | **EXISTS** | `EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric {f : ℕ →* F} (h : ∀ {p}, p.Prime → ‖f p‖ < 1) (s : Finset ℕ) : Summable (fun m : factoredNumbers s ↦ ‖f m‖) ∧ HasSum (fun m : factoredNumbers s ↦ f m) (∏ p ∈ s with p.Prime, (1 - f p)⁻¹)` | `NumberTheory/EulerProduct/Basic.lean:297` |
| Smooth numbers | EXISTS | `Nat.smoothNumbers` + ~25 lemmas | `NumberTheory/SmoothNumbers.lean:240` |
| Euler product, general | EXISTS | `EulerProduct.eulerProduct_hasProd`, `…_completely_multiplicative_hasProd`, `riemannZeta_eulerProduct` | `NumberTheory/EulerProduct/{Basic,DirichletLSeries}.lean` |
| **Least** prime factor `p(a)` | EXISTS (full API) | `Nat.minFac`, `.minFac_prime`, `.minFac_dvd`, `.minFac_le`, `.minFac_le_of_dvd`, `.minFac_pos` | `Data/Nat/Prime/Defs.lean:218, 290, 287, 310, 300, 305` |
| **Largest** prime factor `P(a)` | **MISSING** | zero hits for `maxPrimeFac` / `largestPrimeFactor` / `primeFactors.max` across all 8264 files | — |
| `Nat.primeFactors` | EXISTS | `Nat.primeFactors : ℕ → Finset ℕ`, `Nat.nonempty_primeFactors : n.primeFactors.Nonempty ↔ 1 < n` | `Data/Nat/PrimeFin.lean:35, 88` |
| `Nat.factorization` | EXISTS | `Nat.factorization : ℕ → (ℕ →₀ ℕ)`, `Nat.support_factorization` | `Data/Nat/Factorization/Defs.lean:50, 56` |
| `ordProj` / `ordCompl` | EXISTS — **camelCase** | notation `ordProj[p] n`, `ordCompl[p] n` — **`ord_proj` / `ord_compl` do NOT exist in v4.32.0** | `Data/Nat/Factorization/Defs.lean:291, 294` |
| `Nat.primesBelow` | EXISTS | `Nat.primesBelow`, `Nat.primesLE` | `NumberTheory/PrimeCounting.lean:129, 132` |
| `Ω(n)` | EXISTS | `ArithmeticFunction.cardFactors` (notation `Ω`) | `NumberTheory/ArithmeticFunction/Misc.lean:259` |
| **Natural / asymptotic density** | **MISSING** | only `schnirelmannDensity` (an *infimum*, not a limit — no finite additivity) | `Combinatorics/Schnirelmann.lean:55` |
| Erdős–Sárközy smooth bound | **MISSING** | no estimate on `Σ_{Ω(n)=k, P(n)≤y} 1/n` | — |

### ⚠️ The one trap to avoid

Do **not** use `EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers`
(`EulerProduct/Basic.lean:316`), despite its convenient shape. Its hypothesis is `Summable f` — i.e.
summability of `f` **over all of ℕ** — which for `f n = 1/n` is the harmonic series and is **false**.
The lemma at **:297** takes the weaker, true hypothesis `‖f p‖ < 1` and is the one that applies.

### Building `P(a)`

`Nat.primeFactors` + `Finset.max'`/`Finset.sup` gives it cheaply, but the API is ours:
```lean
def maxPrimeFac (n : ℕ) : ℕ := n.primeFactors.sup id   -- total; junk value 0 at n ∈ {0,1}
```
`Finset.le_max'` / `max'_le` / `max'_mem` + `Nat.nonempty_primeFactors` yield `P(a).Prime`, `P(a) ∣ a`,
and maximality immediately. Budget one file for the API (`P(ab) = max (P a) (P b)`, interaction with
`minFac`, monotonicity under divisibility). Note `a* = a/P(a)` is a *plain division* — **not**
`ordCompl`, which strips the whole prime power.

### Natural density — the structural gap

Mathlib says so itself, twice: `Combinatorics/Schnirelmann.lean:40` (*"TODO: Define … the natural
density"*) and `MeasureTheory/Function/Intersectivity.lean:103` (*"once we have a natural density
API"*). The paper uses `d(L_a) = (1/a)∏_{p<P(a)}(1−1/p)` and, critically, **finite additivity of `d`
over disjoint unions**. Building a general density API (as a `Filter.Tendsto`) plus its additivity is
a real subproject. **Recommendation: don't.** The `L_a` have an *explicit* density given by a closed
product, and every use in §2–§4 is of the form "these sets are disjoint, so their densities add, and
the total is ≤ 1". That can be carried entirely by the explicit product + `ENNReal.tsum_biUnion`
(§1) — no abstract density functional required. **This decision drives the architecture; make it in
Phase 1 before writing `L_a`.**

---

## 4. Mertens' theorems and explicit prime bounds

### 4a. Mathlib — essentially nothing

| Result | Status | Note |
|---|---|---|
| Mertens 1st / 2nd / 3rd | **MISSING** | `rg -i mertens` over all 8264 files returns **one** hit: a TODO about the *Dedekind–Mertens lemma* (`RingTheory/Polynomial/ContentIdeal.lean:38`), an unrelated algebra result. |
| `Σ_{p≤x} 1/p` asymptotic | **MISSING** | Mathlib knows **divergence only**: `not_summable_one_div_on_primes` (`NumberTheory/SumPrimeReciprocals.lean:68`), `Nat.Primes.not_summable_one_div` (`:89`). No rate, no Meissel–Mertens constant. |
| Rosser–Schoenfeld Thm 7 | **MISSING** | — |
| Prime Number Theorem | **MISSING** | only prerequisites (`LSeries/Nonvanishing.lean`). |
| **`e^γ` numerically** | 🔴 **PARTIAL — and this is the blocker** | `Real.eulerMascheroniConstant` (`NumberTheory/Harmonic/EulerMascheroni.lean:128`) exists, but the *only* bounds are `Real.one_half_lt_eulerMascheroniConstant` (`:167`) and `Real.eulerMascheroniConstant_lt_two_thirds` (`:171`). **`1/2 < γ < 2/3` ⇒ `e^γ ∈ (1.6487, 1.9477)`**; we need `1.7810724…`. The `O(1/n)` sandwich (`:156, :161`) cannot realistically be pushed past ~4 digits. |
| Chebyshev θ, ψ | **EXISTS** | `Chebyshev.theta`, `Chebyshev.psi`, `theta_le_log4_mul_x` (`:195`), `psi_ge'` (`:487`), `pi_le_log4_mul_div` (`:850`) — `NumberTheory/Chebyshev.lean`, 882 lines, 0 sorries. Explicit but only Chebyshev-grade (`log 4 ≈ 1.386` vs the truth `1`), far too crude for RS. |
| Bertrand | EXISTS | `Nat.exists_prime_lt_and_le_two_mul` — `NumberTheory/Bertrand.lean:222` |
| Abel summation | EXISTS | `sum_mul_eq_sub_sub_integral_mul` — `NumberTheory/AbelSummation.lean:129` |

*(Provenance note: `Chebyshev.lean:60` records that parts were upstreamed from PrimeNumberTheoremAnd.
The PNT → Mathlib pipeline is live, so some of the below may land upstream on its own.)*

### 4b. PrimeNumberTheoremAnd — ✅ **VENDORED** (Mertens), 🔴 **REJECTED** (`e^γ`)

> **STATUS UPDATE (post-Phase-0).** The maintainer approved the Apache-2.0 copy. Mertens **has been
> vendored** into `ErdosPrimitive/Vendor/PNT/` and **builds green on v4.32.0, verified axiom-clean.**
> But the `e^γ` half of the plan **turned out to be unusable, and the original entry below was
> wrong.** Both corrections are recorded here rather than quietly edited away.

Repo: `github.com/AlexKontorovich/PrimeNumberTheoremAnd`, HEAD `6739793` (2026-07-11).
Vendoring is reproducible via `scripts/vendor_pnt.py`; see `ErdosPrimitive/Vendor/PNT/README.md`.

| Property | Finding |
|---|---|
| **LICENSE** | ✅ **Apache-2.0**. Copying is fine with attribution + header retention. Done. |
| **Toolchain** | ⚠️ **`leanprover/lean4:v4.31.0`** — one release behind us. Plus 4 extra deps (`LeanArchitect`, `checkdecls`, **`leancert`**, `PrimeCert`). |
| **As a Lake dependency** | ❌ **NO** — Lake needs an exact toolchain match; it would force a downgrade. |
| **As a source to copy** | ✅ **YES — done, for Mertens.** ❌ **NO — for the `e^γ` bounds** (see below). |

#### ✅ Vendored, and machine-verified axiom-clean

All four `#print axioms` to exactly `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no
`Lean.ofReduceBool`. `scripts/check_axioms.sh` now pins them, so a bad re-vendor fails CI.

| Result | Declaration (namespace `Mertens`) | Upstream line |
|---|---|---|
| Mertens 1st (prime form) | `Mertens.sum_log_prime_div_eq` | `IEANTN/Mertens.lean:624` |
| Mertens 2nd (prime form) | `Mertens.sum_prime_div_eq` | `:2064` |
| **Mertens 2nd, explicit error** ⭐ | `Mertens.E₂p.abs_le (hx : 2 ≤ x) : \|E₂p x\| ≤ (log 4 + 6 + E₁) / log x` | `:2120` |
| Mertens 3rd | `Mertens.E₃.bound''` | `:2466` |
| Mertens 3rd, `1/log²` error | `Mertens.E₃.bound'''` | `:2479` |

`IEANTN/Mertens.lean` (2501 lines) has a PNT-internal import closure of exactly **two** files —
itself and `EulerMaclaurin.lean` — plus Mathlib and the strippable `Architect` blueprint DSL. It
does **not** touch LeanCert. That is why it is clean, and it is the whole reason the vendoring
worked.

#### 🔴 REJECTED: the `e^γ` bounds are `native_decide`-contaminated

> ### ⚠️ CORRECTION TO THIS AUDIT
> The Phase-0 entry claimed `EulerMascheroniBounds.lean` was *"495 lines, 0 sorries, Mathlib-only
> deps — a **drop-in fix** for the `e^γ` blocker, the cheapest high-value thing this project can
> do."* **Every part of that except the line count was wrong.** It is not Mathlib-only, and it is
> not usable by us at all.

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

`Lean.ofReduceBool` is outside our permitted axiom set, and contamination is **irreversible**: one
use anywhere in a dependency chain taints every downstream theorem, including the final result.
So `hγ_lo` / `hγ_hi` are unusable, and **`e^γ` to 4+ dp remains an open problem for this project.**

*(LeanCert is itself Apache-2.0 and is perfectly respectable work — it simply makes the opposite
trust trade-off from ours. Its architecture is the same as `girving/interval`: the soundness
theorems are clean, but the certificate check is evaluated natively.)*

**The way through** — the structure of `EulerMascheroniBounds.lean` (Euler–Maclaurin sequences
`γ₁`, `γ₂`, `γ₃`, truncated at `n = 16`) is ordinary, clean Lean. Only the **leaf `log p` bounds**
are dirty. Mathlib can supply those kernel-cleanly via the atanh series —
`Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add`
(`Analysis/SpecialFunctions/Log/Deriv.lean:320, 342`), geometric convergence, rational arithmetic
dischargeable by `norm_num`. **So a kernel-clean `log p` tactic is now the single highest-leverage
thing this project can build: it unblocks `e^γ`, and `e^γ` unblocks every numeric step in the
paper.** See §7.

#### Still upstream, not taken

| Result | Status | Where |
|---|---|---|
| Medium PNT | PROVED | `MediumPNT.lean:3710` |
| **RS-a / RS-b (as Dusart 5.9a/5.9b)** | 🔴 **`sorry`** | `IEANTN/Dusart.lean:705, 716` |

⚠️ PNT's own bounds on the Meissel–Mertens constant `M` are numerically worthless
(`M ∈ [−3.85, 9.14]`, true value `0.26150`). **Fortunately `M` cancels — see §6.**

### 4c. What the paper actually needs

The paper's *only* explicit-prime-bound citation is **Rosser–Schoenfeld 1962, Theorem 7**, in two forms:

> **(RS-a)** `∏_{p<x} p/(p−1) < e^γ log(2x)` for all real `x > 1`.
> **(RS-b)** `1 − 1/(2(log x)²) ≤ μ_x ≤ 1 + 1/(2(log x)²)`, lower for `x > 285`, upper for `x > 1`.

Both are **MISSING** from Mathlib and **`sorry`** in PNT. Proving RS Thm 7 as stated requires an
*effective* zero-free region for `ζ` (Kadiri/Ford-style) — PNT's `Kadiri.lean` has 17 sorries — and is
realistically a multi-person-year effort. **But we probably do not need it as stated**: RS-b's only
role in the paper is as an effective Mertens input, and PNT's `E₂p.abs_le` is *already* an explicit,
proved, effective Mertens 2nd bound. See §6.

---

## 5. Verified numerics — and why V1 is impossible

### 5a. What exists

| Ingredient | Status | Declaration | File:line |
|---|---|---|---|
| `norm_num` proves primality | EXISTS | `Mathlib.Meta.NormNum.evalNatPrime` | `Tactic/NormNum/Prime.lean:181` |
| **`norm_num` primality ceiling** | 🔴 **~25 bits, documented** | *"For numbers larger than 25 bits, the primality proof … is thousands of levels deep, and the Lean kernel seems to raise a stack overflow"* | `Tactic/NormNum/Prime.lean:22–25` |
| π to 20 dp | EXISTS | `Real.pi_gt_d6` / `pi_lt_d6`, `Real.pi_gt_d20` / `pi_lt_d20`; tactics `pi_lower_bound` / `pi_upper_bound` | `Analysis/Real/Pi/Bounds.lean:178, 184, 190, 206, 104, 117` |
| `e` to 9 dp | EXISTS | `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9` | `Analysis/Complex/ExponentialBounds.lean:35, 38` |
| `log 2`, `log 3`, `log 5` | EXISTS | `Real.log_two_gt_d9` / `_lt_d9`, `log_three_gt_d9`, `log_five_gt_d9` | `Analysis/Complex/ExponentialBounds.lean:83, 86, 101, 121` |
| **`log 7` … `log 199`** | **MISSING** | — | — |
| **atanh machinery to derive any `log p`** ⭐ | EXISTS | `Real.sum_range_le_log_div`, `Real.log_div_le_sum_range_add` — geometric convergence; docstring says *"particularly useful for explicit estimates of logarithms"* | `Analysis/SpecialFunctions/Log/Deriv.lean:320, 342` |
| `norm_num` extension for `Real.log`/`exp`/`π` | **MISSING** | no `NormNumExt` in Mathlib mentions any of them | — |
| `native_decide`'s axiom | — | `axiom Lean.ofReduceBool (a b : Bool) (h : reduceBool a = b) : a = b` | `<toolchain>/src/lean/Init/Core.lean:2437` |

**Note:** the old names `Real.pi_gt_3141592` / `pi_lt_3141593` / `pi_gt_314` **do not exist** in
v4.32.0 (zero occurrences, no deprecated aliases). Use the `_d6` / `_d20` names above. The π bounds
file also **moved** to `Analysis/Real/Pi/Bounds.lean`.

### 5b. Interval arithmetic — `girving/interval`

| Property | Finding |
|---|---|
| License | ✅ Apache-2.0 |
| **Toolchain** | ❌ **`leanprover/lean4:v4.27.0-rc1`** — five releases behind us, pinned against Mathlib `master`. Last commit 2026-01-21. **Will not build against our pin.** |
| Core axiom-clean? | ✅ **Yes**, and it *ships a regression test proving it*: `test/axioms.lean:25–28` asserts `#print axioms without_native_decide` = `[propext, Classical.choice, Quot.sound]` over a function using `exp, log, sin, cos, ^, *, /, ⁻¹`. |
| **The `interval` tactic?** | 🔴 **Uses `native_decide`.** `Interval/Tactic/Interval.lean:20` — *"**Warning:** We use `native_decide`, so you must trust the compiler"* — and closes goals with it at `:139`. |
| Verdict | **Not usable as-is.** The *possible* path is: fork, port 4.27 → 4.32, and swap `native_decide` for kernel `decide` (the soundness theorems are already clean). Whether kernel `decide` on their 64+64-bit software floats is fast enough is **untested** — validate on a toy goal before committing. Helps V2–V5; **no help at all for V1.** |

`native_decide` is correctly forbidden: it introduces `Lean.ofReduceBool`, silently expanding the
trusted base to the Lean compiler, the C toolchain, and the CPU. `#print axioms` would report it, and
one use anywhere in a dependency chain permanently contaminates the final theorem.

### 5c. 🔴 V1 — the verdict

**V1 (`μ_p < 1` for the first 10⁸ odd primes, i.e. primes to `2·10⁹`) is NOT achievable
kernel-checked. Not "hard" — not achievable.** Three independent, individually fatal walls:

1. **Primality.** `norm_num`'s per-prime proof term at 31 bits is ~22,360 levels deep — *past* the
   documented ~25-bit stack-overflow ceiling. And there is no verified sieve in Mathlib. Times 10⁸.
2. **Exact rationals are impossible.** `∏_{p<2·10⁹}(1 − 1/p)` in lowest terms has a denominator of
   size `e^{θ(2·10⁹)} ≈ e^{2·10⁹}` — roughly **8.7·10⁸ decimal digits**.
3. **Interval replay.** 10⁸ iterations × (interval multiply + a `log p` to ~10⁻¹² via ~20–30 atanh
   terms) ≈ **10¹⁰–10¹² kernel reduction steps**, a multi-terabyte proof term. The kernel has no fast
   path; a "certificate" it must replay step-by-step is not a shortcut.

**The only viable path is (c): restructure the mathematics so the finite range collapses to
~10⁴–10⁵.** V1 exists solely to license `M := M_{2·10⁹} = 1 + 1/(2 log(2·10⁹)²) = 1.001…`. The
question to answer first is: **how much does the final bound `1.595` degrade if `M` is licensed by a
much smaller verification range?** There is `1.6366 − 1.595 ≈ 0.04` of headroom. Quantifying that
trade-off is the single highest-value experiment available and it costs a day, not a month.

---

## 6. The `f(𝒫) > 1.60` obligation — and the key structural insight

The main theorem's `2 ∉ A` branch needs a certified **lower** bound `f(𝒫) > 1.60`. This is
**not** obtainable by partial summation: the tail satisfies `Σ_{p>X} 1/(p log p) ≈ 1/log X`, so a
partial sum (which *is* a valid lower bound) only reaches `f(𝒫) − 1/log X`. Clearing `1.60` needs
`log X > 27.3`, i.e. **`X > 7·10¹¹`** — some `3·10¹⁰` primes. (Clearing the paper's actual `1.595`
still needs `X > e²⁴ ≈ 2.6·10¹⁰`.) Infeasible either way.

### ⭐ The Meissel–Mertens constant cancels

Write `A(t) = Σ_{p≤t} 1/p = log log t + M + E(t)`. Abel summation against `1/log t`, letting `Y → ∞`,
gives
```
Σ_{p>X} 1/(p log p)  =  −A(X)/log X  +  ∫_X^∞ A(t)/(t log²t) dt
```
and because `∫_X^∞ (log log t + M)/(t log²t) dt = (log log X + M + 1)/log X` **exactly** (substitute
`u = log t`), the `log log X` **and the `M`** terms cancel identically:

> **`Σ_{p>X} 1/(p log p) = (1 − E(X))/log X + ∫_X^∞ E(t)/(t log²t) dt`**

This matters enormously: PNT's bounds on `M` are numerically useless, **but we never need `M`.** We
only need an explicit bound on the Mertens-2nd error `E(t)` — which PNT *has*, proved.

### Two routes

| | Input | Required `X` | Primes to sum |
|---|---|---|---|
| **Route A** — buildable today | PNT's `E₂p.abs_le`, error `O(1/log x)`, explicit `C ≈ 9.003` | `X ≈ 2.2·10⁸` | ~12.1 million | 
| **Route B** — the leveraged one ⭐ | sharpen Mertens 2nd to error `O(1/log²x)` | **`X ≈ 10⁴`** | **1229** |

Route B is the target. `Mertens.E₂p.eq` already shows the `1/log x` loss comes *solely* from `E₁p`
being merely `O(1)` (Chebyshev-grade); feeding in `θ(x) = x + O(x/log²x)` — which PNT **already
proves** (`RS_prime.pnt`) — upgrades `E₂p` to `O(1/log²x)`. The single missing link is making that
constant **effective**. That is the one genuinely new mathematical obligation in this whole area, and
it collapses `f(𝒫) > 1.60` from 12 million certified prime terms to **1229**.

---

## 7. Consolidated verdict

| # | Ingredient | Status |
|---|---|---|
| 1 | tsum over subtypes, `ENNReal` API, disjoint-union split | 🟢 **EXISTS** — better than hoped |
| 2 | `lintegral_tsum` | 🟢 EXISTS |
| 3 | `ℝ≥0∞ → ℝ` bridge (`Summable`) | 🟢 EXISTS |
| 4 | `π/4` integral (interval + singularity) | 🟢 EXISTS — easy |
| 5 | Riemann–Stieltjes sum convergence | 🟡 **MISSING** — elementary but manual |
| 6 | `∫_1^∞ a^{-s} ds` | 🟡 PARTIAL — **not load-bearing**, skip |
| 7 | Euler products; `C_a^v` as `factoredNumbers`; **eq. (3.7)** | 🟢 **EXISTS** — a major win |
| 8 | Smooth numbers | 🟢 EXISTS |
| 9 | `Nat.minFac` (least prime factor) | 🟢 EXISTS |
| 10 | **Largest** prime factor `P(a)` | 🟡 **MISSING** — cheap to build, one file |
| 11 | **Natural density** | 🔴 **MISSING** — structural; recommend routing around it |
| 12 | Mertens (Mathlib) | 🔴 **MISSING** entirely |
| 13 | Mertens (PNT, Apache-2.0) | ✅ **VENDORED & AXIOM-CLEAN** — `ErdosPrimitive/Vendor/PNT/Mertens.lean`, builds green on v4.32.0 |
| 14 | **`e^γ` to 4+ dp** | 🔴 **STILL MISSING & STILL BLOCKING.** Mathlib gives only `e^γ ∈ (1.65, 1.95)`; PNT's bounds are `native_decide`-contaminated and were **rejected**. We must prove this ourselves. |
| 15 | Explicit prime bounds (RS Thm 7) | 🔴 **MISSING** in Mathlib **and `sorry` in PNT** |
| 16 | `log p` for `p ≥ 7` | 🟡 **MISSING** as lemmas; 🟢 atanh machinery exists — **build a kernel-clean tactic. NOW THE #1 INFRASTRUCTURE ITEM** (it is what unblocks `e^γ`). |
| 17 | Interval arithmetic (`girving/interval`) | 🔴 **Not usable** — v4.27, and its tactic uses `native_decide` |
| 18 | **V1 (10⁸ primes)** | 🔴 **IMPOSSIBLE** kernel-checked — restructure the maths |
| 19 | `f(𝒫) > 1.60` | 🟡 hard, but **`M` cancels**; Route B ⇒ only 1229 primes |
| 20 | Erdős–Sárközy smooth bound (Thm 1.5 only) | 🔴 MISSING — *off the critical path* |

### Infrastructure — what unblocks what (updated)

1. ✅ **DONE — Mertens is vendored.** `IEANTN/Mertens.lean` + `EulerMaclaurin.lean` are in
   `ErdosPrimitive/Vendor/PNT/`, building green on v4.32.0 and axiom-clean. This eliminates the
   "Mertens is MISSING" problem outright and hands us the explicit `E₂p.abs_le` that §6 turns into
   `f(𝒫) > 1.60`. Reproduce with `scripts/vendor_pnt.py`.

2. 🔴 **NOW THE #1 ITEM — a kernel-clean tactic for `Real.log p` bounds.** Build it on
   `Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add`
   (`Analysis/SpecialFunctions/Log/Deriv.lean:320, 342`): the atanh series, geometric convergence,
   with the residual rational arithmetic discharged by `norm_num`. **No `native_decide`.**

   This became the critical path when PNT's `LogTables` was rejected. It is what unblocks `e^γ`, and
   `e^γ` gates *every* numeric step in the paper (V1–V5) — including the ones that look trivial.
   Without it, roughly 46 primes below 199 each need a hand-rolled lemma.

3. 🔴 **Then `e^γ` to 4+ dp**, using (2) to supply the leaf `log` bounds and re-deriving the
   Euler–Maclaurin argument of PNT's `EulerMascheroniBounds.lean` (whose *structure* is clean Lean —
   only its leaves are dirty). Target: `γ ∈ [0.577215, 0.577216]`, i.e. `e^γ` to ~6 dp.

*(The Apache-2.0 copy in (1) was approved by the maintainer and has been carried out. Items (2) and
(3) need no further permission — they are original work built on Mathlib alone.)*
