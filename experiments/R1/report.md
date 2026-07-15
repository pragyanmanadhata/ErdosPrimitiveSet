# R1 — go/no-go for the verified-numerics strategy

**Verdict: 🟡 YELLOW — feasible, gated on one bounded piece of analytic work (not on the 10⁸ primes).**

The two numbers that drive it:

1. **Cutoff.** With Rosser–Schoenfeld-strength constants the finite verification needs primes only up
   to **T ≈ 50–100** (not 10⁸). With the constants *actually in our tree* it needs **T ≈ 10¹⁵⁰**
   (infeasible) — but that is due to a **55× too-crude constant**, not a fundamental barrier.
2. **Cost per certified log.** One kernel-clean `Real.log p` bound at 1e-9 accuracy costs **≈ 15
   heartbeats and well under a second of CPU**, and — measured directly — **does not grow with target
   precision** in the needed range. `π(T) × cost` for `T ≈ 10³` is a few thousand cheap bounds:
   minutes, not CI-hours.

So the machinery (finite check + certified logs) is comfortably GREEN. What is *not* in hand is the
analytic input those checks consume beyond `T`: an **effective bound `|μ_x − 1| ≤ C/log x` with an
honest constant `C ≲ 0.38`**. The vendored Mertens has the right *order* but `C ≈ 9`. Closing that
gap is the real R1 deliverable, and it is far smaller than the "Rosser–Schoenfeld from scratch"
framing in the Phase-0 audit.

---

## What the experiment actually established

### The original R1 fear is retired

AUDIT.md's risk R1 said the paper's `μ_p < 1` check over the first **10⁸ odd primes** was
kernel-impossible and therefore project-threatening. **That framing was wrong about the requirement.**
`r1.py` reproduces the paper's Theorem 4.4: `q* = 23` ✓ (TeX: 23), `S₁ = 0.39013` ✓ (TeX: 0.390126),
`C₁ = 0.5463` ✓ (TeX: 0.5463), and the conclusion `B = 2(C₁+C₂) = 1.5836 < 1.595` ✓ (TeX: `≤ 1.595`).
*(Our `C₂ = 0.2455` comes out **tighter** than the TeX's `0.2511`: the paper conservatively bounds
`m_p ≥ μ₂₃` for all `p > 23` (TeX 620), whereas `r1.py` uses the true tail-infimum `inf_{p>23} μ_p =
μ₃₁ = 0.966 > μ₂₃`. That is a valid tightening — it only strengthens the conclusion — and it is
precisely AMBIGUOUS item A2 in `A1_A2_inputs.md`; see weakness 3.)* With the model validated, it then
asks the question the paper never poses: *what verification cutoff `T` does the argument actually
need?*

| model for `μ_x`, `x > T` | minimal `T` closing `B(T) < f(𝒫)` | `π(T)` |
|---|---|---|
| **paper (RS-b: `\|μ−1\| ≤ 1/(2 log²x)`)** | **≈ 50** | **15 primes** |
| vendored (`\|log μ\| ≤ 9.0027/log x`) | ≈ 10¹⁵⁰ | — |

**The paper checks 10⁸ primes; its own argument needs ~50.** The oversizing is inherited from
Lichtman–Pomerance (eq. 1.2), where the same computation served a different purpose. So the finite
check is not the bottleneck under *any* adequate error model — it is ~7 orders of magnitude smaller
than folklore.

### The real bottleneck: order vs constant

`μ_x := e^γ log x ∏_{p<x}(1−1/p)`, and the vendored `Mertens.E₃` is *defined* so that
**`μ_x = exp(E₃ x)`** (Mertens.lean:1890). Bounding `μ` and bounding the Mertens-3rd error `E₃` are
therefore the same problem, and the entire verdict turns on which `E₃` bound we have.

| | order on `μ_x − 1` | constant | `x` for `M(x) ≤ 1.033` |
|---|---|---|---|
| RS-b (paper cites; **we lack**) | `O(1/log²x)` | `1/2` | `x > 73` |
| vendored `E₃`/`E₂p` (**in tree**) | `O(1/log x)` | `9.0027` | `x > e^273 ≈ 10¹¹⁸` |
| **honest** `O(1/log x)` (achievable) | `O(1/log x)` | **`≈ 0.16`** | `x > e^5 ≈ 150` |

The crucial line is the third. The **true** value of `sup_{x≥2} |μ_x − 1|·log x` is **≈ 0.163**
(attained at `x = 2`, where `μ_2 = 1.2346`; computed by interval arithmetic over all primes `≤ 2000`,
and `μ_x → 1` faster than `1/log x` so the sup is at the left end). Feasibility needs `C ≲ 0.38`
(to reach `T ≤ 10⁵`). **`0.16 < 0.38`: an order-1 bound with the honest constant is enough.**

So the vendored `C = 9` is **≈ 55× too crude**, and the crudeness is entirely structural: `E₃.abs_le`
is proved by routing through `E₂p` (the Mertens-*2nd* error, `Σ 1/p`), inheriting its slack `+6` and
`E₁ ≈ 1.6`, instead of bounding the product `∏(1−1/p)` directly. **You do not even need
Rosser–Schoenfeld's better order** — you need the honest order-1 constant. That is a bounded task: the
asymptotic `E₃ = O(1/log x)` is *already proved and vendored* (`Mertens.E₃.bound`); what is missing is
an *explicit, small* constant, obtained by bounding `E₃` directly rather than via `E₂p`.

### V7 — the certified `f(𝒫) > 1.595` lower bound — tells the same story

The `2 ∉ A` branch needs a certified lower bound on `f(𝒫) = Σ_p 1/(p log p)`. Using the
Abel-summation identity (AUDIT.md §6; the Meissel–Mertens constant `M` cancels):

| model | min `X` for `f(𝒫) > 1.595` | `π(X)` |
|---|---|---|
| paper (`\|E\| ≤ 1/(2 log²t)`) | `X = 100` | 25 primes |
| vendored (`\|E\| ≤ 9/log t`) | `> 2·10⁶` (≈ `10⁸` by extrapolation) | ~5·10⁶ |
| honest order-1 (`C ≈ 0.16`) | `X ≈ 11` | ~5 primes |

Same pattern, same fix: gated on the honest Mertens constant, nothing else.

---

## Part B — one certified `log p` bound is cheap, and flat in precision

`LogCost.lean` proves rational bounds on `Real.log 2` and `Real.log 9973`, at ~1e-6 and ~1e-9, via
the audited series lemmas `Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add`, arithmetic by
`norm_num` over ℚ, **no `native_decide`**.

| data point | method | series `n` | `#count_heartbeats` | `#print axioms` |
|---|---|---|---|---|
| `log 2` ~1e-6 | direct, `x = 1/3` | 7 | 15 | `[propext, Classical.choice, Quot.sound]` ✅ |
| `log 2` ~1e-9 | direct, `x = 1/3` | 11 | 15 | ✅ |
| `log 9973` ~1e-6 | **reduction** `13·log2 + atanh(1781/18165)` | 7 / 6 | 15 | ✅ |
| `log 9973` ~1e-9 | reduction | 12 / 10 | 15 | ✅ |

All eight one-sided bounds compile and are axiom-clean (the standard three, verified by `#print
axioms`). A **negative control** — the false bound `0.6931472 < log 2` — correctly *fails* to prove,
confirming the bounds are genuine, not vacuous.

Three findings on cost:

1. **`#count_heartbeats` is the wrong instrument here** and the mission's cap (4·10⁶) is never
   approached. A scaling probe (`Scale.lean`, series `n = 5, 10, 20, 40, 80`) returns **15 heartbeats
   for every `n`** — heartbeats count elaborator `whnf` steps and are blind to the kernel checking of
   the `norm_num`-emitted ℚ certificate, which is the cost that actually grows. (For calibration: a
   trivial `norm_num` proof of `1 + 1 = 2` costs *42* heartbeats — more than the `n = 80` series.)
2. **Wall-clock on this machine is unusable for microbenchmarks.** Two back-to-back `import Mathlib`
   baselines gave `real` 423 s and 7431 s (load average ~12 from concurrent Lean). The load-independent
   signal is `user` time: the whole `Scale.lean` (import + 5 theorems, `n` up to 80) is **8.55 s
   user**, dominated by the Mathlib import; the theorems themselves are sub-second and do not grow.
3. **Argument reduction shifts cost onto a shared base.** `log 9973 = 13·log 2 + atanh(1781/18165)`
   works because the residual `x = 0.098` converges fast, but the `13×` multiplies the `log 2` error,
   so 1e-9 on `log 9973` needs ~1e-11 on `log 2` (hence `n_log2` jumps 7→12 while `n_y` only 6→10).
   **Implication for the fleet:** the per-prime marginal cost is dominated by a single, *amortisable*
   high-precision `log 2`; each prime then adds only a short low-`x` residual series.

**Extrapolation.** For `T ≈ 10³` (`π(T) = 168` primes) the numeric fleet is ~168 residual-series
bounds plus one shared `log 2` — comfortably minutes of kernel time, far under the "few CI-hours" bar.
Even the crude-constant `T = 10⁶` would be ~78 k bounds, still plausibly within a CI budget. The
finite check is **not** the constraint.

---

## Implied spec (if we pursue this)

| knob | value | why |
|---|---|---|
| prime count `π(T)` | **≈ 50–200** (needs the honest-constant μ bound); ≈ 10⁴ as a safety cushion | from A3, RS-strength / honest-order-1 row |
| per-`log` precision | **1e-9** ample; 1e-6 likely enough | A4: even `1e-6` log rel-err clears the margin bar |
| per-bound heartbeat budget | **< 100** (observed 15; cap 4·10⁶ is irrelevant) | Part B |
| `e^γ` precision needed | **≈ 3 decimals** (interval width `1e-3`) | A4: width `1e-3` already gives margin `0.047 ≥ 2×` slack `9e-4` |
| **the actual blocker** | **effective `\|μ_x − 1\| ≤ C/log x`, `C ≲ 0.38`** | §"order vs constant" |

The `e^γ` line is the pleasant surprise: **A4 shows every `(e^γ width, log rel-err)` pair in the grid
clears the bar**, the loosest being `(1e-3, 1e-6)`. So `e^γ` to ~3 decimals suffices for the numerics —
we do *not* need the 6-decimal `e^γ` that motivated vendoring PNT's (rejected) `EulerMascheroniBounds`.
Mathlib's `e^γ ∈ (1.65, 1.95)` is still too wide (width ~0.3), but closing it to `1e-3` is a *much*
smaller ask than 6 decimals.

---

## Top 3 weaknesses of this analysis

1. **The honest-constant claim is empirical, not proved.** `sup|μ_x−1|·log x ≈ 0.16` was computed by
   sampling `μ_p` over primes `p ≤ 2000` with interval arithmetic, using `μ_x → 1`'s known decay to
   argue the sup sits at `x = 2`. That is convincing but is *not* a proof that a Lean-provable
   order-1 bound with `C ≲ 0.38` exists — extracting an effective constant from `E₃.abs_le`'s proof
   (or re-deriving one) could surface slack I have not modelled. **This is the one thing to verify
   before betting the milestone on it.** Everything downstream is conditional on it.

2. **Optimistic cost modelling on two axes.** (a) `#count_heartbeats` provably under-measures kernel
   cost here (it is constant in `n`), and wall-clock was too noisy to substitute, so the "sub-second,
   flat" claim rests on `user`-time and small-`n` extrapolation — a genuine `T = 10⁶` fleet was never
   run end to end. (b) The `π(T) × cost` extrapolation assumes the residual-series bounds compose
   without super-linear blow-up (e.g. a giant `linarith` context); untested past 8 theorems in one
   file.

3. **Unresolved fidelity items feed the cutoff model.** `A1_A2_inputs.md` flags four `AMBIGUOUS`
   TeX points; two touch this analysis. **A2** (TeX 620: `m_p ≥ μ₂₃` for `p > 23`, stronger than
   Lemma 2.4's stated `m_q ≥ μ₁₉`) means the `m_q` lower-bound table a formalization uses must be
   re-derived from the bold `μ_q` table, not from Lemma 2.4 as printed; if that re-derivation is
   looser than assumed, `C₁`/`C₂` grow. **A4** (the split point `q*` is `M`-dependent and the TeX
   hard-codes `23`) is handled — `r1.py` recomputes `q*` per `T` — but for the *vendored* rows `q*`
   is capped at the `≤300` table, so those (already RED) `B` values are lower bounds on the true `B`,
   i.e. the vendored case is if anything *worse* than shown. Neither weakness touches the paper-model
   or honest-constant conclusions.

---

## Bottom line for the roadmap

- **Retire "R1 = the 10⁸ primes."** The finite check is ~50–200 primes and each certified log is cheap
  and precision-flat. That fear was a mis-scoping.
- **The live blocker is a single analytic lemma:** an effective `|μ_x − 1| ≤ C/log x` with `C ≲ 0.38`
  (an honest, *direct* Mertens-3rd constant). Order-1 suffices; RS-b's better order is not required.
  This is **strictly smaller** than the Phase-0 "Rosser–Schoenfeld Theorem 7 from scratch" (R3) —
  the asymptotic is already vendored (`Mertens.E₃.bound`); only the constant is missing.
- **`e^γ` to ~3 decimals is enough** (A4), so the rejected PNT `EulerMascheroniBounds` was never the
  right dependency anyway — a much cheaper `e^γ` interval will do.
- **Next experiment (before committing):** read `Mertens.E₃.abs_le`'s proof and either extract its
  implicit constant or re-derive an honest one, and check it lands `≲ 0.38`. That single number
  flips this verdict from YELLOW to GREEN or RED.
