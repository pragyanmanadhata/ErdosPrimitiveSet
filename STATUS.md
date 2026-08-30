# Project status

The elementary proofs are in place; the main theorem remains unfinished. The first-party
library contains 47 proved lemmas: 46 across the five supporting modules, plus the
prime-index identity in `Main.lean`. Seven statements in `Main.lean` still use `sorry`.

The next mathematical obstacle is an effective Mertens or prime-counting estimate with
sufficiently small constants. Experiment R2 found that the routes examined do not meet
either target. The density argument also needs a design decision. Neither issue affects
the completed elementary proofs.

## 1. Completed work

| File | Results | Paper |
|---|---|---|
| `Basic.lean` | Weight values at 0 and 1, positivity, finiteness, zero characterization, sum monotonicity, disjoint-union additivity, least-prime-factor partition, and primitive-set facts including `A_2 = {2}` when `2 ∈ A` | §§1–2; Theorem 1.2 |
| `PrimeFactor.lean` | Largest prime factor `maxPrimeFac`, membership, primality, divisibility, maximality, comparison with `minFac`, prime values, and `astar = a / P(a)` | §1 notation |
| `LMultiples.lean` | `LMul`, cofactor divisibility, trichotomy, set containment, Corollary 2.2, divisibility monotonicity of `P`, transitivity of L-divisibility, and L-primitivity | Lemma 2.1, Corollary 2.2, Definition 1.6 |
| `Combinatorics.lean` | Abel summation identity and the mass rearrangement inequality | Lemma 4.1 |
| `Integral.lean` | Antiderivative, continuity, singular integrability, and `∫₀¹ dv/(2√v(1+v)) = π/4` | Proposition 4.2 |
| `Main.lean` | `erdosConstant_eq_erdosSum_setOf_prime`, proved by `rfl` | Index-type identity |

The supporting modules have no `sorry`. Their recorded axiom checks use only
`propext`, `Classical.choice`, and `Quot.sound`.

Other work already in the repository:

- Lean and Mathlib are pinned to `v4.32.0`; `lake-manifest.json` records exact revisions.
- Mertens' first, second, and third theorems are vendored from PrimeNumberTheoremAnd under
  Apache-2.0. The selected results compile on the pin and pass the axiom check.
- The original arXiv source was checked byte-for-byte against the e-print. The paper
  outline records statements, dependencies, constants, and finite checks.
- `scripts/count_sorries.sh` enforces stub placement. Its recorded positive and negative
  controls passed. `scripts/check_axioms.sh` checks the target and selected vendored results.
- R1 measures logarithm-proof costs; R2 corrects R1's product convention and feasibility
  targets, then evaluates the available analytic bounds.
- `prs/maxPrimeFac/` contains the separate Mathlib proposal, verification file, and review
  notes. Its computable `Nat.maxPrimeFac` definition has not replaced the local definition.

### Remaining statements in `Main.lean`

`erdos_primitive`, `erdosConstant_lt_top`, `erdosConstant_gt`, `erdosConstant_lt`,
`summable_erdosWeightReal_of_isPrimitive`, `summable_erdosWeightReal_primes`, and
`erdos_primitive_real`.

The lower bound `erdosConstant_gt` is needed for the planned `2 ∉ A` argument. The upper
bound `erdosConstant_lt` is a separate estimate and is not required for the main theorem.

## 2. Dependency summary

The detailed source references and evidence levels are in [AUDIT.md](AUDIT.md).
That file records the original audit; the R1/R2 reports supersede its early cost estimates.

| Ingredient | Current state |
|---|---|
| Subtype sums, `ENNReal` monotonicity, disjoint unions, and `lintegral_tsum` | Available in Mathlib |
| `π/4` integral | Proved locally |
| Riemann–Stieltjes sum limit for Proposition 4.2 | Still needed; proposed proof uses integral comparisons |
| Euler product (3.7), `Nat.factoredNumbers`, smooth numbers, least prime factor | Available in Mathlib |
| Largest prime factor | Defined and proved locally |
| Natural density and finite additivity | No suitable API identified in the pinned audit; representation remains open |
| Mertens' theorems | Vendored and checked; explicit `E₂p.abs_le` is available |
| Effective bound on `μ_x` with sufficiently small constants | Not supplied by the routes examined in R2 |
| Precise `e^γ` and a reusable `log p` tactic | Still needed; the atanh proof method was tested in R1 |
| Rosser–Schoenfeld Theorem 7 | No proved result meeting the project's requirements was found |
| `girving/interval` | Unverified for this project; requires a source, toolchain, and axiom check before use |
| `∫_1^∞ a^{-s} ds` and the paper's §§5–6 / Theorem 1.5 | Not needed for Theorem 1.2 |

## 3. Remaining risks

### R1: finite verification cost

[R1](experiments/R1/report.md) showed that the paper's `10⁸`-prime cutoff is a precision
choice, and that individual logarithm bounds can be proved by kernel-checked rational
arithmetic. [R2](experiments/R2/report.md) corrected three conclusions of that first study:

- R1 used a sharper suffix minimum, producing `C₂ = 0.24548` instead of the paper's upper
  bound `0.251135`. Its check `B < 1.5955` did not establish exact reproduction of the paper.
- The paper's strict product `∏_{p<x}` differs at primes from the vendored `∏_{p≤x}`.
  Transferring the upper envelope needs a left-limit argument.
- R1's `C ≲ 0.38` target bypassed Theorem 4.4's `1.60` endpoint and used the uncertified
  decimal `f(𝒫) ≈ 1.6366`. At `T = 10⁶`, the corresponding ceiling is `0.3765352`;
  preserving the paper's chain gives `0.0591523` there, or `0.0492936` at `T = 10⁵`.

With the paper's external Rosser–Schoenfeld bound, the unchanged chain needs a cutoff near
49,339 rather than R1's estimate near 50. A cutoff of `10⁵` includes 9,592 primes.
These counts are far below `10⁸`, but no large collection of certificates has been run end
to end. The reported 15-heartbeat cost under-measures kernel checking, and wall-clock
measurements were affected by concurrent Lean processes.

### R2: precision of `e^γ`

Mathlib gives `1/2 < γ < 2/3`, hence `e^(1/2) < e^γ < e^(2/3)`. R1's A4 grid suggests that
an interval of width `1e-3` may suffice: every tested `(e^γ width, log relative error)` pair
passed its margin check, including `(1e-3, 1e-6)`. That is a conditional numerical finding,
not a Lean proof or a substitute for R3.

PNT's `EulerMascheroniBounds.lean` cannot be copied unchanged. Its dependency chain is:

```text
EulerMascheroniBounds → LogTables → LeanCert.Tactic.IntervalAuto
                                      → interval_decide → native_decide
                                      → Lean.ofReduceBool
```

The initial audit missed these imported dependencies. A possible replacement is to prove
`log p` bounds using `Real.sum_range_le_log_div` and `Real.log_div_le_sum_range_add`, then
adapt the Euler–Maclaurin argument. R1 tested the logarithm method. Further numerical
infrastructure should wait for the analytic input in R3.

### R3: an effective bound on `μ_x`

R2's calculations and source survey are in [its report](experiments/R2/report.md).
Both numerical scripts completed their outward-rounded assertions; those calculations
are not kernel proofs.

The paper uses strict `μ_x`; the vendored error term gives non-strict `ν_x`, with
`μ_q = ν_q · q/(q−1)` at a prime. Bounds transfer on the upper-envelope side by left limits;
the prime-infimum side needs the correction factor. Numerical estimates give a constant
near `0.00447` at cutoff `10⁵`, well below the required one. R1's earlier global estimate
`0.16` missed the larger excursion near `7⁺`, about `0.404`.

Using the paper's bound `B₀ = 1.5931787`, R2 obtains:

| Target at cutoff `10⁵` | Required order-1 constant |
|---|---:|
| Preserve Theorem 4.4: `f(A) < 1.60` | `C* ≈ 0.04929` |
| Compare with `f(𝒫) ≈ 1.6366` (requires separate certification) | `C* ≈ 0.31378` |

Neither target is met by the routes examined:

- Direct `E₂p.abs_le`: `C ≈ 13.65` at `10⁵`, tending to `9.00`.
- Tightened route with finite `E₁` through `10⁴`: `C ≈ 2.355`, tending to `2.14`.
- The literal witness in `E₃.abs_le` is `13.003`; R1's `9` was the `E₂p` coefficient.
- Increasing the cutoff without a stronger estimate requires about `e^502` in the
  tightened route, beyond a practical finite verification.

The cancellation identity `E₂p = δ/log x − ∫δ/(t log²t)`, with `δ = E₁p + E'`, is useful
only with an effective bound on `δ`. The pinned source has crude `E₁p.le/ge` and an
existential boundedness result; the audit found no effective convergence bound.

The PNT+ survey at revision `2ee1aa2` (Lean `v4.32.0`) found no usable candidate among the
results examined. `Dusart.theorem_5_9a` is unfinished; `FKS2.corollary_23_all` depends on
12 numerical stubs according to its upstream documentation; `Kadiri` has 15 stubs; and
the effective Chebyshev route depends on LeanCert. The full PNT+ import closure was not
rebuilt, so any future candidate still needs a compiled axiom probe.

The missing input is an effective estimate such as `|μ_x − 1| ≤ D/log²x` with
`D ≲ 5.4` for the looser target or `D ≲ 0.55` for the strict one at the report's cutoff
budget. Rosser–Schoenfeld gives `D = 0.5`. Obtaining such an estimate requires substantial
analytic work; the alternatives are to formalize a sufficiently sharp `θ/ψ` estimate or
change the proof to tolerate the available bounds. This is a maintainer decision.

### R4: density arguments

The paper uses `d(L_a)` and finite additivity over disjoint unions. Mathlib's
`schnirelmannDensity` is an infimum and does not supply that API.

The proposed alternative is to work with the explicit formula
`d(L_a) = (1/a)∏_{p<P(a)}(1−1/p)` and prove the required inequalities for disjoint families
directly. `ENNReal.tsum_biUnion` handles the sum decomposition, but the density bound still
needs proof. Decide between this approach and a general density API before developing
Proposition 3.3. The existing divisibility theory of `LMul` does not settle that choice.

### R5: a certified lower bound on `f(𝒫)`

The `2 ∉ A` branch needs `f(𝒫) > 1.60`. In the Abel tail identity, the Meissel–Mertens
constant cancels, leaving an explicit `E₂p` bound as the required input. The vendored
coefficient `9.002728` still requires a large finite prefix.

R1's empirical `0.16` product constant cannot be reused as an `E₂p` bound. A sharper
`E₂p` estimate could address both this tail calculation and R3; a direct product estimate
alone would not certify the prime-sum tail. Reassess the cost once a suitable analytic
estimate is available.

## 4. Next work

The elementary part of milestone M1 is complete: weights and sums, largest prime factor,
L-multiples, Lemma 4.1, and the integral. R1 and R2 have also completed the initial
feasibility studies. The remaining work is:

1. Choose the analytic approach for R3 before building more numerical certificates.
2. Settle the density representation, then develop the density inequalities and
   Proposition 3.3.
3. Complete the Riemann–Stieltjes limit and assemble §4 once its inputs are available.
4. Narrow the broad Mathlib imports when practical; memory pressure has made some local
   builds take about 50 minutes.

Theorem 1.5 and §§5–6 remain outside the scope of M1 and the proof of Theorem 1.2.

## 5. Verification and maintenance

The earlier claim that CI had never run is outdated. Both the Lean build and blueprint
jobs passed at commit `60e8138` on July 14, 2026
([run 29304824213](https://github.com/pragyanmanadhata/ErdosPrimitiveSet/actions/runs/29304824213)).
That run predates the supporting proofs added since then.

Local blueprint history is retained for troubleshooting: the Phase-0 PDF build could not
run without TeX; the web build failed with `TypeError: unhashable type: 'definition'` in
`plastexdepgraph`, on both Python 3.12 and a retry with plasTeX master. Missing `kpsewhich`
was the suspected cause, but that diagnosis was not tested locally. The subsequent CI
blueprint success confirms a working build environment, not the exact cause of that
local failure. Declaration-link checks remain a separate task.

The original eight-stub count fell to seven when the prime-index identity was proved.
The earlier tally of 42 supporting declarations also understated the current code: there
are 46 supporting lemmas plus the identity in `Main.lean`.

The August 29, 2026 documentation pass shortens comments and reports, updates stale
progress notes, and consolidates conventions in `AGENTS.md`. A comment-stripped comparison
confirms that the library's Lean terms are unchanged. `lake build` passed (8,665 jobs),
`count_sorries.sh` found the same seven designated stubs, and `check_axioms.sh --allow-sorry`
reported no unexpected axioms. The build also retains three existing `push_neg`
deprecation warnings. Original paper sources, vendored Lean files,
licenses, and experiment outputs are retained unchanged. Free disk space before the cache
check was about 11 GiB; the cache was already complete.

The audit's correction about generated names remains relevant: `tsum_subtype` exists even
though text search misses its generated declaration. Compile a probe before recording an
API as absent. See `AGENTS.md` for the full verification rules.

## 6. Open decisions

No design choices were resolved by the documentation pass. The source markers remain:

- Primary `ℝ≥0∞` statement and real-valued corollary.
- Separate `erdosWeightReal` helper versus `toReal` expressions.
- Subtype sums versus indicator sums.
- Definition of `erdosConstant` over `Nat.Primes` versus the set of primes; the equality
  between them is already proved.
- Exact rational numerical targets `8/5` and `1637/1000`.
- Namespace for `maxPrimeFac`.
- Partial-sum formulation of Lemma 4.1 versus a wrapper in the paper's notation.

The earlier question about keeping `2 ≤ a` in `IsPrimitive` is also unchanged; it matches
the paper's domain. The approved Mertens vendoring is complete. Any additional vendoring,
new dependency, or change to the proof requirements still needs maintainer approval.
