# R1: initial numerical feasibility study

This is the initial R1 assessment. [R2](../R2/report.md) revises the product convention,
estimated constants, and feasibility conclusion. The measurements and tables below are
retained as a record of the first study; use R2 for the current requirements.

R1's initial assessment was conditional: finite verification appeared manageable if a
sufficiently strong effective Mertens bound could be proved. It estimated a cutoff
`T ≈ 50–100` under a Rosser–Schoenfeld model, compared with `T ≈ 10¹⁵⁰` under the vendored
constants. Those estimates used a modified final bound, not the unchanged Theorem 4.4.

The logarithm probe reported about 15 heartbeats per one-sided bound at `1e-9` accuracy.
CPU measurements suggested a low cost, but the heartbeat counter did not measure the
kernel work well, and a large collection of proofs was never timed end to end.

The provisional target was an effective bound `|μ_x − 1| ≤ C/log x` with `C ≲ 0.38`.
R2 later separated the targets, extracted the actual `E₃` witness, and found that the
available routes do not supply a sufficiently small constant.

## Cutoff calculations

### Verification cutoff

The initial audit treated the paper's check of `μ_p < 1` over `10⁸` odd primes as a fixed
requirement. R1 instead varied the cutoff. The script obtained `q* = 23`, `S₁ = 0.39013`,
`C₁ = 0.5463`, and `B = 2(C₁+C₂) = 1.5836`, compared with the paper's `q* = 23`,
`S₁ = 0.390126`, `C₁ = 0.5463`, and `B ≤ 1.595`.

The smaller value came from `C₂ = 0.2455`: R1 used the suffix minimum `μ₃₁ = 0.966`
instead of the paper's conservative `μ₂₃` bound, which gives `C₂ ≤ 0.2511` (TeX line 620).
That modification meant the check was not an exact reproduction of Theorem 4.4. The table
also compares against the uncertified decimal `f(𝒫) ≈ 1.6366`; R2 recomputes the paper's `μ₂₃` case; comparison with `1.6366` remains conditional on
a separately certified lower bound for `f(𝒫)`.

| model for `μ_x`, `x > T` | minimal `T` closing `B(T) < f(𝒫)` | `π(T)` |
|---|---|---|
| paper (RS-b: `\|μ−1\| ≤ 1/(2 log²x)`) | ≈ 50 | 15 primes |
| vendored (`\|log μ\| ≤ 9.0027/log x`) | ≈ 10¹⁵⁰ | — |

This calculation showed that the cutoff could be varied. The paper inherited its large
check from Lichtman–Pomerance (equation 1.2). It did not establish that the unchanged
Theorem 4.4 works with a cutoff near 50; R2 gives the corrected requirement.

### Required analytic bound

R1 identified the strict product `μ_x := e^γ log x ∏_{p<x}(1−1/p)` with `exp(E₃ x)`.
That identity needs correction at primes: the vendored definition uses `p ≤ x`.
R2 derives the factor `p/(p−1)` and the left-limit transfer. The following table records
the original comparison, including the empirical `0.16` estimate later corrected by R2.

| | order on `μ_x − 1` | constant | `x` for `M(x) ≤ 1.033` |
|---|---|---|---|
| RS-b (paper cites; we lack) | `O(1/log²x)` | `1/2` | `x > 73` |
| vendored `E₃`/`E₂p` (in tree) | `O(1/log x)` | `9.0027` | `x > e^273 ≈ 10¹¹⁸` |
| R1 empirical model (superseded) | `O(1/log x)` | `≈ 0.16` | `x > e^5 ≈ 150` |

R1 estimated `sup_{x≥2} |μ_x − 1|·log x ≈ 0.163` by sampling primes through 2,000,
then compared that value with its provisional `C ≲ 0.38` target. R2 showed that this missed
the excursion just after 7: the numerical supremum over reals is about `0.404`.

The study also treated `9.0027` as an `E₃` constant. It is the coefficient in the
`E₂p` estimate; the witness constructed inside `E₃.abs_le` is about `13.0027`. The idea
of seeking a smaller order-1 constant remains a possible route, but its existence was
not established by these computations.

### V7: prime-sum lower bound

The `2 ∉ A` branch needs a certified lower bound on `f(𝒫) = Σ_p 1/(p log p)`. Using the
Abel-summation identity (AUDIT.md §6; the Meissel–Mertens constant `M` cancels):

| model | min `X` for `f(𝒫) > 1.595` | `π(X)` |
|---|---|---|
| paper (`\|E\| ≤ 1/(2 log²t)`) | `X = 100` | 25 primes |
| vendored (`\|E\| ≤ 9/log t`) | `> 2·10⁶` (≈ `10⁸` by extrapolation) | ~5·10⁶ |
| empirical order-1 (`C ≈ 0.16`) | `X ≈ 11` | ~5 primes |

These were conditional estimates. In particular, an empirical product constant cannot
be used as an `E₂p` bound without proof; R2 records that distinction.

---

## Part B: logarithm-proof costs

`LogCost.lean` proves rational bounds on `Real.log 2` and `Real.log 9973`, at ~1e-6 and ~1e-9, via
the audited series lemmas `Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add`, arithmetic by
`norm_num` over ℚ, no `native_decide`.

| data point | method | series `n` | `#count_heartbeats` | `#print axioms` |
|---|---|---|---|---|
| `log 2` ~1e-6 | direct, `x = 1/3` | 7 | 15 | `[propext, Classical.choice, Quot.sound]` Verified |
| `log 2` ~1e-9 | direct, `x = 1/3` | 11 | 15 | Verified |
| `log 9973` ~1e-6 | reduction `13·log2 + atanh(1781/18165)` | 7 / 6 | 15 | Verified |
| `log 9973` ~1e-9 | reduction | 12 / 10 | 15 | Verified |

All eight one-sided bounds compile and are axiom-clean (the standard three, verified by `#print
axioms`). A negative control — the false bound `0.6931472 < log 2` — correctly *fails* to prove,
providing a check against accidentally proving a weaker statement.

Three findings on cost:

1. The heartbeat counter does not capture the relevant cost. The cap of `4·10⁶` was never
   approached. A scaling probe (`Scale.lean`, series `n = 5, 10, 20, 40, 80`) returns 15 heartbeats
   for every `n` — heartbeats count elaborator `whnf` steps and are blind to the kernel checking of
   the `norm_num`-emitted ℚ certificate, which is the cost that actually grows. (For calibration: a
   trivial `norm_num` proof of `1 + 1 = 2` costs *42* heartbeats — more than the `n = 80` series.)
2. Wall-clock measurements were too noisy for this comparison. Two back-to-back `import Mathlib`
   baselines gave `real` 423 s and 7431 s (load average ~12 from concurrent Lean). The whole `Scale.lean` run
   (import plus five theorems, `n` up to 80) recorded 8.55 s of user CPU time. R1 inferred a
   small per-theorem cost from that aggregate measurement; it did not time each kernel
   check separately.
3. Argument reduction shifts cost onto a shared base. `log 9973 = 13·log 2 + atanh(1781/18165)`
   works because the residual `x = 0.098` converges fast, but the `13×` multiplies the `log 2` error,
   so 1e-9 on `log 9973` needs ~1e-11 on `log 2` (hence `n_log2` jumps 7→12 while `n_y` only 6→10).
   Reuse across primes: the per-prime marginal cost is dominated by a single, *amortisable*
   high-precision `log 2`; each prime then adds only a short low-`x` residual series.

Extrapolation. At `T ≈ 10³`, there are 168 primes, so the proposed construction uses
about 168 residual-series bounds and one shared `log 2` bound. R1 estimated minutes of
kernel time. At `T = 10⁶`, the count rises to about 78,000 bounds. Neither collection was
run end to end, so these are projections rather than measured build times.

## Provisional requirements

| knob | value | why |
|---|---|---|
| prime count `π(T)` | ≈ 50–200 (needs the provisional bound on μ); ≈ 10⁴ as a safety cushion | from A3, RS-strength / empirical order-1 row |
| per-`log` precision | 1e-9 ample; 1e-6 likely enough | A4: even `1e-6` log rel-err clears the margin bar |
| per-bound heartbeat budget | < 100 (observed 15; cap 4·10⁶ is irrelevant) | Part B |
| `e^γ` precision needed | ≈ 3 decimals (interval width `1e-3`) | A4: width `1e-3` already gives margin `0.047 ≥ 2×` slack `9e-4` |
| required analytic input | effective `\|μ_x − 1\| ≤ C/log x`, `C ≲ 0.38` | Required analytic bound above |

Every `(e^γ width, log relative error)` pair tested in A4 met the required margin,
including `(1e-3, 1e-6)`. These experiments suggest that an `e^γ` interval of width `1e-3`
may suffice for that model. Mathlib's bounds `1/2 < γ < 2/3` are too wide, but six-decimal
bounds appear unnecessary.

## Limitations

1. The empirical constant was not proved and was later corrected. Sampling prime
   values did not bound the supremum over all real `x`. R2 corrects the convention and
   the missed excursion. The existence of a sufficiently small effective bound remains
   a separate mathematical obligation.

2. Optimistic cost modelling on two axes. (a) `#count_heartbeats` provably under-measures kernel
   cost here (it is constant in `n`), and wall-clock was too noisy to substitute, so the "sub-second,
   flat" claim rests on `user`-time and small-`n` extrapolation — a `T = 10⁶` collection was never
   run end to end. (b) The `π(T) × cost` extrapolation assumes the residual-series bounds compose
   without super-linear blow-up (e.g. a giant `linarith` context); untested past 8 theorems in one
   file.

3. Unresolved fidelity items feed the cutoff model. `A1_A2_inputs.md` flags four `AMBIGUOUS`
   TeX points; two touch this analysis. A2 (TeX 620: `m_p ≥ μ₂₃` for `p > 23`, stronger than
   Lemma 2.4's stated `m_q ≥ μ₁₉`) means the `m_q` lower-bound table a formalization uses must be
   re-derived from the bold `μ_q` table, not from Lemma 2.4 as printed; if that re-derivation is
   looser than assumed, `C₁`/`C₂` grow. A4 (the split point `q*` is `M`-dependent and the TeX
   hard-codes `23`) is handled — `r1.py` recomputes `q*` per `T` — but for the *vendored* rows `q*`
   is capped at the `≤300` table, so those (already RED) `B` values are lower bounds on the true `B`,
   i.e. the vendored case is if anything *worse* than shown. R2 revisits the resulting cutoff and constant claims.

---

## Follow-up

R1 led to the R2 study of the Mertens constants. That study corrected the cutoff model and
found that the routes examined do not provide the needed estimate. The logarithm proofs
and their cost measurements remain useful. Further certificate generation should wait
for a suitable analytic input; see [R2](../R2/report.md) and [STATUS.md](../../STATUS.md).
