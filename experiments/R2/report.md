# R2: effective Mertens bounds

R1 found that finite verification could be practical if a sufficiently strong effective
Mertens bound were available. R2 asks whether the pinned vendored results, Mathlib lemmas,
and finite kernel computations can supply that bound.

The routes examined do not meet either target constant. The additional effective
prime-counting results surveyed in PrimeNumberTheoremAnd depend on unfinished proofs or
numerical methods outside this project's axiom requirements. Part 4 states the missing
analytic input. This is the report's RED outcome.

Everything numeric below is recomputed with outward-rounded `mpmath.iv` intervals and exact
`fractions.Fraction` prime products, in `experiments/R2/r2.py` (audit + routes + final constants) and
`experiments/R2/r2_part0.py` (convention + ladder). Outputs: `r2_output.txt`, `part0_output.txt`.

---

## Part 0: product conventions

The paper and the vendored theorem use different product cutoffs. The distinction matters
when transferring bounds at primes.

| | definition | cutoff |
|---|---|---|
| paper `mu_x` | `e^gamma log x prod_{p < x}(1-1/p)` | strict `p < x` (TeX eq 2.1, `EPSC15.tex:334`) |
| vendored `nu_x = exp(E₃ x)` | `e^gamma log x prod_{p <= floor x}(1-1/p)` | non-strict `p <= floor x` (`Mertens.lean:1890`) |

They agree for non-integer `x`; at a prime `q` they differ by exactly `q/(q-1)`:

> `mu_q = nu_q · q/(q-1)`   (factor 2 at p=2, 7/6 at p=7, → 1 for large p). Checked numerically:

```
   q    mu_q(strict)   nu_q(nonstrict)   mu/nu    q/(q-1)
   2      1.2345453       0.6172727        2.0        2.0
   7      0.9242152       0.7921844      7/6        7/6
  23      0.9550909       0.9135652    23/22      23/22
```

Use in the proof:

| side of the chain | object | strict vs non-strict |
|---|---|---|
| M side — `M_x = sup_{y>=x, real} mu_y` (Lemma 2.4 upper; feeds `b_q, C_1, C_2`) | sup over reals | AGREE. `mu = nu` off the integers, and at a prime the transfer is by the left limit `mu_q = lim_{y↑q} nu_y` (machine-verified: both `0.98899...` at q=101) — no constant loss. |
| m_q side — `m_q = inf_{p>=q, prime} mu_p` (Lemma 2.4 lower) | inf over primes | DIFFER by `p/(p-1)`. The paper's `m_q` uses strict `mu_p`; the vendored `E₃` gives `nu_p = mu_p·(p-1)/p`. Recovering `m_q` costs the `p/(p-1)` correction (a real factor at small primes). |

### Numerically estimated constants by convention and cutoff

The quantity of interest is `sup_{x >= x1} |f_x - 1| · log x`, the smallest constant
a `C/log x` bound could use. The following values come from finite numerical sampling;
they do not certify the supremum over the infinite tail. Because the M-side sups agree, both conventions give the same sup over reals:

| `x1` | strict `mu` | non-strict `nu` | argmax |
|---:|---:|---:|---|
| 2 | 0.40439 | 0.40439 | x = 7⁺ |
| 7 | 0.40439 | 0.40439 | x = 7 |
| 30 | 0.22365 | 0.22365 | x = 31 |
| 100 | 0.15911 | 0.15911 | x = 113 |
| 1000 | 0.043289 | 0.043289 | x = 1129 |
| 10⁵ | 0.0044703 | 0.0044703 | x = 102679 |

> Correction to R1. R1 reported the empirical constant as "≈0.16". That was `|mu_p - 1|·log p` at the
> prime `p=2` — the sup over *primes* of the upper excursion. The numerical estimate over reals is
> 0.404 (at `x=7⁺`, where strict `mu` drops to `nu_7 = 0.792` as 7 enters the product). So the
> estimated constant is larger than R1 reported — in both conventions, which agree.
>
> At cutoff `x1 = 10⁵`, the numerical estimate is `0.00447`, below the requirement
> `C*(10⁵) = 0.0493`. The limiting coefficient from the best route examined is about
> `2.14`: roughly 44 times that requirement and 480 times the numerical estimate.
> The difference between the product conventions does not change the feasibility result
> at this cutoff.

The prime-infimum side needs the `p/(p−1)` correction and finite checks at small primes.
The upper-bound transfer uses left limits. Neither resolves the gap in analytic constants.

---

## Part 1: target constants and cutoff estimates

The chain proves `f(A) <= 2(C_1 + C_2)`, and both `C_1, C_2` are linear in `M` (the common upper
envelope). Interval recomputation (paper-faithful, `mu_23` tail as in TeX eq 4.6):

```
mu_7 = 0.9242152   mu_19 = 0.9467217   mu_23 = 0.9550909
S_1 = 0.3901258    K_1 = 0.5457278     K_2 = 0.2508615
B_0 = 2(K_1+K_2) = 1.5931787   (upper bound for f(A) when M=1)
```

So `f(A) <= B_0 · M`, with `M = 1 + <bound>/log^k T` after a finite prefix through `T`. The
requirement on `M` depends on the endpoint:

| target | meaning | `M*` | `M*-1` | `C*` (order-1) at `T=10^5` |
|---|---|---:|---:|---:|
| reproduce Thm 4.4 | `f(A) < 1.60` (the paper's stated intermediate) | 1.004282 | 0.004282 | 0.04929 |
| close the conjecture | `f(A) < 1.6366` (conditional on certifying `1.6366 ≤ f(P)`) | 1.027255 | 0.027255 | 0.31378 |

> Reconciling R1 and the earlier R2 draft. R1's "`M ≤ 1.033`, `C ≈ 0.38`" is the close-conjecture
> target, but computed with R1's *tightened* `B_0 ≈ 1.584` (it used the true tail-inf `mu_31` instead
> of the paper's conservative `mu_23`). The paper-faithful value is `M* = 1.0273`, `C* = 0.314`. The
> earlier R2 draft used the reproduce-Thm-4.4 target (`C* = 0.049`). Both are legitimate; the
> verdict is RED for both (below). The three values `0.049`, `0.31`, and `0.38` are calculated in `r2_part0.py`.

### Cutoff estimates

Minimal cutoff `T` (hence `pi(T)`) admitting a bound of a given (order, constant), with
feasible ≡ `pi(T) <= 10^5`:

| target | order | constant | min `T` | `log10 pi(T)` | feasible? |
|---|---:|---:|---:|---:|:--:|
| close conj. | 1 | 0.16 | 355 | 1.8 | Yes |
| close conj. | 1 | 0.38 | 1.1·10⁶ | 4.9 | Yes (break-even) |
| close conj. | 1 | 0.50 | 9.3·10⁷ | 6.7 | No |
| close conj. | 1 | 2.14 (route a, tightened) | e⁷⁸·⁵ | 32 | No |
| close conj. | 1 | 9.0 (direct `E₂p.abs_le`) | e³³⁰ | 141 | No |
| close conj. | 2 | 4.4 | 3.3·10⁵ | 4.4 | Yes (break-even) |
| close conj. | 2 | 9.0 | 7.8·10⁷ | 6.6 | No |
| Thm 4.4 | 1 | 0.05 | 1.2·10⁵ | 4.0 | Yes (break-even) |
| Thm 4.4 | 2 | 0.50 | 4.9·10⁴ | 3.7 | Yes |

The two break-evens (close-conjecture target, at the `pi(T) <= 10^5` boundary `T ≈ 1.3·10⁶`):

- order-1: `C <= (M*-1) log T = 0.384`  — the earlier target of about 0.38.
- order-2: `D <= (M*-1) log^2 T = 5.40`  — compared with the earlier target of about 4.4. Rosser–Schoenfeld gives `D = 1/2`,
  which is about 11 times smaller than this ceiling.

The routes examined are order-1 with a large
constant (`C ≈ 2.14` or `9.0`), and no in-tree route reaches order-2 at all. Order-2 is what
RS / an effective PNT would give, and would meet the numerical requirements at a practical cutoff. Order-1 needs `C ≲ 0.38`, and the
best route is `2.14` — 5.6× over the loosest break-even, 44× over the strict target.

---

## Part 2: constants in the vendored bound

The four pinned results (`scripts/check_axioms.sh` confirms each is `[propext, Classical.choice,
Quot.sound]`):

| decl | statement | line |
|---|---|---|
| `sum_log_prime_div_eq` | `sum_{p<=x} log p/p = log x + E₁p x` | 624 |
| `sum_prime_div_eq` | `sum_{p<=x} 1/p = loglog x + M + E₂p x` | 1697 |
| `E₂p.abs_le` | `2<=x → \|E₂p x\| <= (log 4 + 6 + E₁)/log x` | 1730 |
| `E₃.bound'''` | `prod_{p<=x}(1-1/p) - e^{-γ}/log x = O(1/log²x)` (no public constant) | 2032 |

`E₃.abs_le` is stated existentially, without a named numerical constant. Reading its proof (`Mertens.lean:1987`) exposes the witness
it constructs:

```lean
theorem E₃.abs_le : ∃ C, ∀ x, 2 ≤ x → |E₃ x| ≤ C / log x := by
  refine ⟨4 + (log 4 + 6 + E₁), fun x hx ↦ ?_⟩   -- K = 4 + 9.0027 = 13.0027
```

So the correct reading of the "≈9" figure (R1 called it the E₃ constant — it is not):

| quantity | value | what it is |
|---|---:|---|
| `A = log 4 + 6 + E₁` | 9.00273 | the coefficient in `E₂p.abs_le` (Mertens-2nd) |
| `K = 4 + A` | 13.00273 | the witness inside `E₃.abs_le` (Mertens-3rd) — R1's "9" was wrong here |
| `log T (e^{K/log T} - 1)` at `10⁵` | 24.11 | the actual `\|mu-1\|` coefficient from the *literal* witness |

Attribution of `A = 9.00273`, through `E₂p.eq` (`E₂p(x) = E₁p(x)/log x − ∫_x^∞ E₁p(t)/(t log²t) dt`):

| donor | source bound | contribution |
|---|---|---:|
| `E₁p` upper | `E₁p <= log 4 + 4` (`E₁p.le`, via `psi_le_const_mul_self`) | 5.38629 |
| `E₁p` lower | `E₁p >= -2 - E₁`, `E₁ <= (5 log 2 + 3)/4` | 3.61643 |
| sum | `A = (log 4 + 4) + (2 + E₁)` | 9.00273 |
| `E₃` correction tail `R(x)` | `<= 4/x <= 4/log x` (`sum_M_eq_summand_le'`) | +4 → `K = 13.00273` |

Largest donor: the `E₁p` upper bound `log 4 + 4 = 5.386` (both sides of `|E₂p|` inherit it),
and within it the primitive `+4` — which comes from using Mathlib's coarse
`Chebyshev.psi_le_const_mul_self` (`ψ(x) ≤ (log 4 + 4)x`) rather than a sharp `ψ(x) ≈ x`. A sharper effective `ψ` bound would reduce this contribution.

---

## Part 3 — routes (in-tree inputs only)

### (a) Cancellation and the missing estimate

The proposed route: in `E₂p.eq`, write `E₁p(t) = -E' + δ(t)`, where `E'` is the Mertens-1st
limiting constant (`sum_{p<=x} log p/p → log x - E'`, `E' ≈ 1.3325`). The identity

`∫_x^∞ dt/(t log²t) = 1/log x`  (exact, `u = log t`)

makes the `E'` terms cancel:

> `E₂p(x) = δ(x)/log x - ∫_x^∞ δ(t)/(t log²t) dt`  — in terms of `δ` alone (verified by hand + numerics).

So the route needs an effective bound on `δ(t) = E₁p(t) + E'`. The tree does not contain one, or
even the statement that `E₁p` converges. The complete list of `E₁p` facts in `Mertens.lean`:

| decl | line | what it gives |
|---|---|---|
| `E₁p.le` | 483 | `E₁p <= log 4 + 4` (effective but crude: the Chebyshev `+4`) |
| `E₁p.ge` | 674 | `E₁p >= -2 - E₁` (effective but crude) |
| `E₁p.bounded` | 687 | `∃ c > 0, ∀ x>=1, \|E₁p x\| <= c` — `∃c`, ineffective, and only "bounded", not "→ -E'" |

There is no `Tendsto E₁p`, no `E'` constant, no `|E₁p + E'|` bound. The cancellation argument therefore lacks its effective input. Without an effective `δ`, the cancellation still runs
but you must feed it the *crude* `E₁p.le/ge`, and you land on their spread, not on `δ`:

A *different*, purely-in-tree tightening (Stirling `log⌊x⌋! ` + Chebyshev `θ(x) ≤ x log 4`, no `E'`)
gives `E₁p(x) ∈ [-1 - E₁ + (1-log x)/x, log 4 - 1 + (1+log x)/x]`; the Stirling `-1` cancels through
the same identity, leaving

`|E₂p(x)| <= (log 4 + E₁ + (log X + 2)/X)/log x`,  and after exact exp-conversion to `|mu-1|`:

| route (a) at `X = 10⁵` | limiting constant | multiple of `C*`(0.049) | of break-even (0.38) |
|---|---:|---:|---:|
| with source `E₁ = 1.616` | 3.431 | 70× | 9.0× |
| with finite `E₁ = 0.7563` (sum over `p<=10⁴`, +1229 log certs) | 2.355 | 48× | 6.2× |

The limit as `X→∞` is `log 4 + E₁_finite = 2.14` — an order-1 lower limit set by the `log 4` term and the `E₁` correction constant. A finite prefix does not reduce this limiting coefficient enough to meet either target.

### (b) Survey the rest of PrimeNumberTheoremAnd

The survey covered the additional effective results in PNT+ revision `2ee1aa2`, which
uses Lean `v4.32.0`. Its FKS2 work includes explicit prime-counting tables. The review
checked transitive imports for `LeanCert`, `native_decide`, and `TrustedNumerics`, and
inspected unfinished proofs and documentation.

| candidate | effective? | in-file sorries | `LeanCert`/native_decide in closure | usable? |
|---|---|---:|---|---|
| `Dusart.theorem_5_9a` — `prod(1-1/p) = e^{-γ}/log x·(1+E)`, `\|E\| <= 0.2/log³x`, `x>=2.28·10⁶` | potentially suitable if proved | — | — |  the proof is `:= by sorry` |
| `Dusart.theorem_5_6/5_7` (explicit Mertens 2nd/1st) | yes | (file: 33) | yes (`LeanCert.Tactic`) |  unfinished proof and native computation dependency |
| `FKS2.corollary_23_all` (the surveyed FKS2 result) | yes (explicit `π`/`θ` tables) | FKS2Cor23: 0 but imports `FKS2TrustedNumerics` (12 sorries) | yes |  its own docstring states `#print axioms corollary_23_all` reports `sorryAx` |
| `Chebyshev` (IEANTN, effective) | yes | 0 | yes — imports `LeanCert.CertifiedBounds.Chebyshev` + `LeanCert.Tactic` |  native_decide |
| `Kadiri` (explicit zero-free region) | yes | 15 (its sublemmas are `sorry` by design, docstring:149) | no (`Architect, Batteries, Mathlib` only) |  no native computation dependency found; proof unfinished |
| `Buthe`, `FKS2` | yes | 8 / 2 | yes |  native computation dependency and unfinished proof |
| `Erdos392` (0 in-file sorries) | — | 0 | yes (via `LogTables → LeanCert`) |  native computation dependency; this is Erdős *problem 392* (factorizations of `n!`), unrelated to the primitive set conjecture |

None of the candidates examined supplied an effective proved bound within the allowed
axiom set. The obstacles were unfinished proofs, numerical leaves using LeanCert, or both.
`FKS2.corollary_23_all` has no local stubs but depends on 12 numerical stubs, according to
its upstream documentation.

The import dependencies and unfinished proofs were checked in the source. The `sorryAx`
result for `corollary_23_all` is reported in the upstream docstring; the full PNT+ import
closure was not built to reproduce that check. Before using a candidate result, verify
its axioms with a compiled probe.

### (c) Threshold trade — prove the bound only for `x >= x1'`, verify the gap

Two sub-questions:

- *Can a larger `x1'` make the normalized constant meet `C*`?* No. Route (a) → `2.14`, route (b) →
  `9.00`, as `x1' → ∞`. Both floors exceed every target. No finite prefix repairs the infinite tail.
- *Can a huge prefix make the absolute tail small enough to close `B_0 M < 1.60` directly?*
  The resulting estimate is beyond practical computation: the required cutoff is `e^{502}` (finite-`E₁` route)
  or `e^{2108}` (direct) — i.e. `pi(T) ≈ 10^{215}` … `10^{912}` certified primes.

---

## Part 4: missing analytic input

None of the routes examined meets the cutoff budget at either target:

| route | limiting order-1 `C` | vs break-even 0.38 (loose) | vs `C*` 0.049 (strict) |
|---|---:|---:|---:|
| direct `E₂p.abs_le` (baseline) | 9.00 (→13.65 at 10⁵) | 24× | 185× |
| (a) tightened skeleton, finite `E₁` | 2.14 (→2.36 at 10⁵) | 5.6× | 44× |
| (b) PNT+ survey | — | *no usable effective bound found among the candidates* | — |
| (c) threshold trade | 2.14 (limit) | never | never |

Required analytic input:

> An effective, axiom-clean bound, for all real `x >= x1` (some fixed `x1 <= ~10⁶`), of either shape:
>
> - order-2: `|mu_x - 1| <= D/log²x` with `D <= 5.4` (loose) / `<= 0.55` (strict) — e.g. an effective
>   `|prod_{p<=x}(1-1/p) - e^{-γ}/log x| <= D'·/log³x`. A candidate is `Dusart.theorem_5_9a`
>   (`D' = 0.2`), which exists in PNT+ but is `sorry`. RS Theorem 7 (`D = 1/2`) also suffices, with
>   ~11× margin, and is stronger than necessary.
> - order-1: `|E₂p(x)| <= c/log x` with `c <= 0.033` (strict) / `<= 0.38` (loose) — a 274×
>   sharpening of the vendored `9.00`. Equivalently, the missing `δ`-bound of route (a): effective
>   `|E₁p(t) + E'| <= (small)/…` for `t >= t0`.

Either reduces to the same underlying fact the tree lacks: an effective `θ(x)`/`ψ(x) ≈ x` estimate
with a small constant (equivalently effective Mertens with `1/log²` error). Mathlib has only
Chebyshev-grade `θ(x) <= x log 4`; PNT+ has the right statements but they are `sorry` (Dusart/Kadiri)
or `native_decide` (LeanCert-Chebyshev). The project should not schedule chapter-E Lean engineering
around the vendored constant; it first needs this estimate.

---

## Part 5: limitations

1. `mpmath.iv` is outward-rounded but is not a kernel proof. The pen-and-paper reductions
   (the `E'`/Stirling cancellations, the `∫ = 1/log x` identity, monotonicity of `L ↦ L(e^{D/L}-1)`)
   and the finite prime enumerations are informal. `r2.py`/`r2_part0.py` are decision experiments; any
   future GREEN input still needs rational endpoints and Lean proofs of the reductions.
2. `x1 = 10⁵` and `B_0` are choices. `x1 = 10⁵` is R1's feasibility bar, not the TeX's; `C*` moves
   linearly with `log x1`, and `B_0` depends on whether you use the paper's `mu_23` tail (1.5932) or
   R1's tightened `mu_31` (≈1.584). The report gives the full handoff curve and both `B_0`s; no
   plausible choice rescues an in-tree route (the routes' floors, 2.14/9.0, are order-1 and meet neither
   target within the practical cutoff budget), so the conclusion is robust to these choices even though the exact multiples
   are not.
3. The PNT+ axiom result was quoted, not reproduced. The survey used import inspection,
   stub counts, and the upstream docstring. It did not rebuild the roughly 200-module
   closure. A future use of any candidate must include a compiled axiom probe.
