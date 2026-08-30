# R1: input notes for parts A1 and A2

These notes record the initial R1 reading. [R2](../R2/report.md) corrects the product
convention, the inferred `E₃` constant, and the cutoff requirements. The original formulas
and tables are retained below to make those corrections traceable.

A1 records requirements extracted from `EPSC15.tex`; the paper outline was used as an
index. Differences are recorded in §A1.4. A2 records the available vendored results and
compares their bounds with the paper's requirements.

## A1.1 Product and error conventions

The paper's central quantity (TeX 333–335, eq. 2.1) is

> `μ_x := e^γ · log x · ∏_{p < x} (1 − 1/p)`

and Mertens' third theorem is exactly the statement `μ_x → 1`. Every numeric verification in the
paper is a statement about `μ`.

The vendored `Mertens.E₃` is *defined* (Mertens.lean:1890) as

```lean
noncomputable def E₃ (x : ℝ) : ℝ :=
  ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log (1 - (1:ℝ)/p) + log (log x) + eulerMascheroniConstant
```

i.e. `E₃ x = Σ_{p≤x} log(1 − 1/p) + log log x + γ`. Exponentiating,

> `μ_x = exp(E₃ x)`.

This was R1's identification of the product with the exponentiated error. It fails at
prime `x` because the paper's cutoff is strict and the vendored cutoff is not. R2 derives
the correction and explains how to transfer the bounds.

## A1.2 Numerical inputs for Theorem 1.2

Ordered by the chain that produces `f(A) ≤ f(𝒫)`. Off-critical-path items (§5, §6, Thm 1.5) excluded.

| ID | Inequality (exact) | TeX | Quantities entering | Range |
|---|---|---|---|---|
| V1 | `μ_p < 1` for every odd prime `p ≤ T` — with `T = 2·10⁹` in the paper ("the first 10⁸ odd primes"). Combined with "`μ_x` is increasing on `(p,p']` for consecutive primes", this yields `μ_x < 1` for real `2 < x ≤ 2·10⁹`. | 368 | `e^γ`, `log p`, `∏_{q<p}(1−1/q)` | odd primes `≤ 2·10⁹` |
| V2 | the table of `μ_q` to 4 s.f. for all primes `q ≤ 199`; the running infima are the bold entries `μ₇=0.9242, μ₁₉=0.9467, μ₂₃=0.9551, μ₃₁=0.9660, μ₄₇=0.9718, μ₁₁₃=0.9749, μ₁₉₉=0.9844`. Also `μ₂ = 1.235 > 1`. | 369–382 | same | primes `≤ 199` |
| V3 | `μ₁₉₉ < μ_p` for primes `199 < p ≤ 300`; and `μ₁₉₉ < 0.9846 < 1 − 1/(2(log x)²)` for `x > 300`. | 383 | same + RS lower bound | primes `199 < p ≤ 300` |
| V4 | `b_q > log q / log(2q)` iff `q ≤ 23` (eq. 4.3), where `b_q := (π/4)·(M_q/m_q²)·μ_q`. "Checked directly for `q < 47`"; for `q ≥ 47`, `log47/log94 ≥ .847 > .834 ≥ b_q`. | 580–583 | `b_q`, `π`, `log` | primes `3 ≤ q < 47` |
| V5 | `Σ_{2<p≤23} (1/m_p²)·d(L_p) = 0.390126…`; `C₁ = (π/4)·M·e^γ·0.39012… = 0.5463…`; `C₂ ≤ (π/4)·(M e^γ/μ₂₃²)·∏_{p≤23}(1−1/p) = 0.251135…`; and `2C₁ > .722 > 1/log 4`. | 620–641 | `e^γ`, `π`, `μ_q`, exact prime products | primes `≤ 23` |
| V6 | Final: `f(A) ≤ 2(C₁+C₂) ≤ 1.595 < 1.60`. | 636–641 | above | — |
| V7 | `f(𝒫) = Σ_p 1/(p log p) = 1.6366…` — needed as a lower bound `f(𝒫) > 1.595`. The paper does not prove this; it cites Cohen (TeX 129). | 129, 586 | `log p`, a Mertens-type tail bound | all primes |

### The analytic input all of this rests on

The paper's only explicit-prime-bound citation is Rosser–Schoenfeld 1962, Theorem 7 (TeX 362–366):

> (RS-b)  `1 − 1/(2(log x)²) ≤ μ_x ≤ 1 + 1/(2(log x)²)`,
> lower valid for `x > 285`, upper valid for `x > 1`.

Both halves are used:

* the upper half + V1 gives `M_x := sup_{y≥x} μ_y ≤ 1 + 1/(2(log T)²)` for all `x > 2`;
* the lower half + V2/V3 gives `m_q := inf_{p≥q} μ_p ≥ μ₇` / `μ₁₉` / `1 − 1/(2(log q)²)`.

## A1.3 The role of the finite cutoff

`M_x = sup_{y ≥ x} μ_y` is what appears in `b_q`, `C₁`, `C₂`. Split the sup at the verification
cutoff `T`:

```
M_x  ≤  max( sup_{x ≤ y ≤ T} μ_y ,  sup_{y > T} μ_y )
     ≤  max( 1 ,  1 + 1/(2 (log T)²) )                      [V1 gives the first; RS-b the second]
     =  1 + 1/(2 (log T)²)   =:  M(T)
```

V1 bounds the finite part of the supremum by 1. Its cost is `π(T)` logarithm evaluations,
and its benefit is the resulting `M(T)`. R1 varies that cutoff instead of fixing it at the
paper's `2·10⁹`, inherited from Lichtman–Pomerance (equation 1.2, TeX line 163).
The small-prime lower bounds `m_q` in V2/V3 require primes only through 300.

## A1.4 Differences and interpretation questions

| # | Item | Status |
|---|---|---|
| D1 | The outline says the `10⁸`-prime check is "load-bearing … it is what licenses `M`". True but misleading: it is what licenses *a good* `M`. A smaller `T` licenses a weaker `M`, and the outline never says the trade-off exists. Corrected here. | DIFF — outline is incomplete, TeX wins |
| D2 | Outline V7 says a naive partial sum needs `X > 7·10¹¹` (for `1.60`). The TeX's actual requirement is `f(𝒫) > 1.595` (eq. 4.8 gives `1.595`; `1.60` is the rounded statement of Thm 4.4). The weaker target needs `X > e²⁴ ≈ 2.6·10¹⁰`. Both are infeasible, so nothing downstream changes. | DIFF — cosmetic |
| A1 | TeX 383: *"(In practice we shall only need `μ_q` for `q = 7, 19`.)"* This is false as written for the whole paper: eq. (4.6)/(4.7) (TeX 620–631) use `μ₂₃` directly, and the `b_q` table (TeX 560–570) needs `μ_q` up to `q = 47`. The parenthetical is true only of *Lemma 2.4's own statement*. | AMBIGUOUS — TeX 383. Read narrowly; do not use it to scope the numerics. |
| A2 | TeX 620 bounds `m_p ≥ μ₂₃` for `p > 23`. Lemma 2.4 only asserts `m_q ≥ μ₁₉` on `7 < q ≤ 300`, which is *weaker*. The step is nevertheless valid, because the bold table gives `inf_{p ≥ 29} μ_p = μ₃₁ = 0.9660 > μ₂₃`. But it is used without comment, and a formalization must re-derive it from the table rather than from Lemma 2.4. | AMBIGUOUS — TeX 620. |
| A3 | TeX 583: `b_q ≤ (π/4)(M_{2·10⁹}/m_47)² ≤ .834` — the exponent `²` makes this `(M/m)²`, but `b_q := (π/4)(M_q/m_q²)μ_q`. These agree only if `μ_q ≤ M_q`, which is true. Presentational, not a defect. | AMBIGUOUS — TeX 583, benign. |
| A4 | The split point `23` in eq. (4.3) is derived from `M`. If `M` grows (smaller `T`), the crossing `b_q = log q/log 2q` moves to a larger `q*`, and `C₁`/`C₂` re-split. The TeX never parameterises this. `r1.py` recomputes `q*` for each `T` rather than hard-coding `23`. | AMBIGUOUS — structural; handled, not assumed. |

---

## A2: vendored results

### A2.1 Pinned results and supporting lemmas

From `ErdosPrimitive/Vendor/PNT/Mertens.lean` (all verified `#print axioms` =
`[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Line | Validity |
|---|---|---|---|
| `Mertens.sum_prime_div_eq` | `∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ)/p = log (log x) + M + E₂p x` | 1697 | all `x` |
| `Mertens.E₂p.abs_le` | `2 ≤ x → \|E₂p x\| ≤ (log 4 + 6 + E₁) / log x` | 1730 | `x ≥ 2` |
| `Mertens.E₁.le` | `E₁ ≤ (5 * log 2 + 3) / 4` | 602 | — |
| `Mertens.E₁p.le` / `.ge` | `1 ≤ x → E₁p x ≤ log 4 + 4` ; `1 ≤ x → E₁p x ≥ -2 - E₁` | 483 / 674 | `x ≥ 1` |
| `Mertens.sum_log_prime_div_eq` | Mertens 1st (prime form) | 624 | `x ≥ 1` |
| `Mertens.E₃.bound''` | `∏_{p≤x}(1−1/p) ~[atTop] exp(−γ)/log x` | 2021 | asymptotic |
| `Mertens.E₃.bound'''` | `(∏_{p≤x}(1−1/p) − exp(−γ)/log x) =O[atTop] (1/(log x)²)` | 2032 | asymptotic |
|  `Mertens.E₃.abs_le` | `∃ C, ∀ x ≥ 2, \|E₃ x\| ≤ C / log x` | 1987 | `∃ C`; R2 extracts the witness from its proof |

The explicit constant. `log 4 + 6 + E₁` with `E₁ ≤ (5 log 2 + 3)/4 = 1.61643…` gives

> `C_vend := log 4 + 6 + E₁ ≤ 9.00273…` — and the bound is `C_vend / log x`, i.e. `O(1/log x)`.

### A2.2 The existential Mertens-3rd bound

`E₃.abs_le` states `∃ C, …`, and `E₃.bound'''` is an `IsBigO` statement. R1 did not extract
a numerical witness from those statements. R2 later inspected the proof of `E₃.abs_le`
and found the witness `4 + (log 4 + 6 + E₁)`.

The best we can do is route through Mertens 2nd. Writing `R(x) := Σ_{p>x} [log(1−1/p) + 1/p]`
(absolutely convergent, `|R(x)| ≤ 1/x` by `|log(1−1/p)+1/p| ≤ 1/(p(p−1))` and telescoping),
`Mertens.M.eq` (`M = γ + Σ_p [log(1−1/p)+1/p]`, line 1886) plus `sum_prime_div_eq` give the exact
identity

> `E₃(x) = − E₂p(x) − R(x)`,  hence  `|log μ_x| ≤ C_vend/log x + 1/x`.

This was the bound used in R1. R2 checks the constant and the transfer to strict `μ`.

### A2.3 Comparison with the paper

| | paper (RS-b) | ours (vendored) | ratio |
|---|---|---|---|
| bound on `\|log μ_x\|` | `≈ 1/(2 (log x)²)` | `≤ 9.0027/log x + 1/x` | — |
| order | `O(1/log²x)` | `O(1/log x)` | different order |
| constant | `1/2` | `9.0027` | `18×` |
| value at `x = 2·10⁹` | `0.00109` | `0.4203` | 385× worse |
| `x` needed for `\|log μ_x\| ≤ 0.027` | `x > 73` | `x ≥ e^333 ≈ 10^145` | — |

The two bounds have different decay orders: `1/log x` in the vendored estimate versus
`1/log²x` in Rosser–Schoenfeld. With the listed constants, increasing the cutoff does not
produce a practical verification range. This motivated the numerical comparisons in
`r1.py`; [R2](../R2/report.md) gives the corrected constants and requirements.
