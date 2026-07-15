# STATUS — end of Phase 0 (+ approved PNT vendoring)

**Date:** 2026-07-13 · **Phase:** 0 complete; first Phase-1 action taken (Mertens vendored).
**Proofs attempted on the target:** none, by design.

---

## 1. What exists

| Item | State |
|---|---|
| Lean project, Lean `v4.32.0` + Mathlib **release tag `v4.32.0`** | ✅ pinned, `lake-manifest.json` committed |
| `lake exe cache get` + `lake build` | ✅ **green — zero errors** (8660 jobs), 8 `sorry` warnings (all intended; vendored files add none) |
| `ErdosPrimitive/Defs.lean` | ✅ definitions only, **no sorries**, design rationale in docstrings |
| `ErdosPrimitive/Main.lean` | ✅ target + 7 side statements, **all `sorry`** (the designated stubs) |
| `references/arxiv-2202.02384/EPSC15.tex` + `paper_outline.md` | ✅ arXiv LaTeX source (**sha256-verified byte-identical to the e-print**) + full statement/constant inventory |
| `AUDIT.md` | ✅ every ingredient EXISTS / PARTIAL / MISSING, source-verified with `file:line` |
| `scripts/count_sorries.sh` | ✅ enforces "no sorry outside designated stubs"; **positive + negative tested** |
| `scripts/check_axioms.sh` | ✅ tripwire for `[propext, Classical.choice, Quot.sound]` |
| `.github/workflows/ci.yml` | ⚠️ written, **never executed** (no remote yet) |
| `blueprint/` | 🔴 sources written, but **NEITHER `leanblueprint web` NOR `pdf` has ever run successfully** — see §5. Do not trust the blueprint until this is fixed. |
| **`ErdosPrimitive/Vendor/PNT/`** | ✅ Mertens 1st/2nd/3rd vendored from PrimeNumberTheoremAnd (Apache-2.0), building green on v4.32.0, **`#print axioms` = `[propext, Classical.choice, Quot.sound]`**. Reproducible via `scripts/vendor_pnt.py`. |
| **`experiments/R1/`** | ✅ **NEW** — go/no-go probe for verified numerics. `r1.py` (cutoff solver, reproduces the paper), `LogCost.lean` (kernel-clean log-cost probe, axiom-clean), `report.md` (verdict 🟡), `A1_A2_inputs.md` (TeX ↔ vendored). **Retires the "10⁸ primes" framing of R1.** |
| `CLAUDE.md` | ✅ conventions for future sessions |

**Build verification (actually run):**
```
✔ [8655/8658] Built ErdosPrimitive.Defs
⚠ [8656/8658] Built ErdosPrimitive.Main   ← 8 × "declaration uses `sorry`"
zero errors
```
`scripts/count_sorries.sh` reports **8 sorries, all in `Main.lean`**, and correctly *fails* when a
`sorry` is planted elsewhere (I tested it).

### The 8 designated stubs

`erdos_primitive` (the target) · `erdosConstant_lt_top` · `erdosConstant_eq_erdosSum_setOf_prime` ·
`erdosConstant_gt` (**load-bearing**) · `erdosConstant_lt` · `summable_erdosWeightReal_of_isPrimitive` ·
`summable_erdosWeightReal_primes` · `erdos_primitive_real`

---

## 2. Audit summary

Full detail with `file:line` in [AUDIT.md](AUDIT.md). Verdicts:

| Ingredient | Verdict |
|---|---|
| tsum over subtypes; `ENNReal` API; **disjoint-union split** (`ENNReal.tsum_biUnion`) | 🟢 EXISTS — *better than hoped* |
| `ENNReal.tsum_mono_subtype`, `ENNReal.summable`, `ENNReal.summable_toReal` | 🟢 EXISTS, no side conditions |
| `MeasureTheory.lintegral_tsum` | 🟢 EXISTS |
| **`π/4` integral** | 🟢 EXISTS — *easy* (~15–30 lines; the singularity is free) |
| Riemann–**Stieltjes** sum convergence | 🟡 MISSING — elementary but manual |
| `∫_1^∞ a^{-s} ds` | 🟡 PARTIAL — **not load-bearing** (intro only); skip it |
| **Euler product eq. (3.7)** + `C_a^v` as `Nat.factoredNumbers` | 🟢 EXISTS — *a major win* |
| Smooth numbers; `Nat.minFac`; `Nat.primeFactors` | 🟢 EXISTS |
| **Largest** prime factor `P(a)` | 🟡 MISSING — cheap, one file |
| **Natural density** | 🔴 MISSING — *structural*; recommend routing around it |
| **Mertens (Mathlib)** | 🔴 MISSING *entirely* (the one `rg -i mertens` hit is an unrelated algebra TODO) |
| **Mertens (vendored from PNT+)** | ✅ **IN-TREE, AXIOM-CLEAN** — incl. the explicit error bound `Mertens.E₂p.abs_le` |
| **`e^γ` to 4+ dp** | 🔴 **STILL MISSING & NOW THE LIVE BLOCKER.** Mathlib gives only `e^γ ∈ (1.65, 1.95)`; PNT's bounds are `native_decide`-contaminated and were **rejected**. See R2. |
| **Rosser–Schoenfeld Thm 7** | 🔴 MISSING in Mathlib **and `sorry` in PNT** |
| `log p` for `p ≥ 7` | 🟡 MISSING; atanh machinery exists — **build a kernel-clean tactic. THIS IS NOW THE #1 INFRASTRUCTURE ITEM** (it unblocks `e^γ`). |
| Interval arithmetic (`girving/interval`) | ⚪ **UNVERIFIED** — could not confirm its Lean version or whether its tactics use `native_decide`. Do not plan around it without a hands-on trial. |
| **V1: `μ_p < 1` for 10⁸ primes** | 🔴 **IMPOSSIBLE** kernel-checked |

---

## 3. Top 5 risks

### ✅ R1 — RETIRED by experiment. The "10⁸ primes" fear was a mis-scoping.
Full write-up in [`experiments/R1/report.md`](experiments/R1/report.md); inputs in
`experiments/R1/A1_A2_inputs.md`. `experiments/R1/r1.py` reproduces the paper's Theorem 4.4 exactly
(`q*=23`, `C₁=0.5463`, `C₂=0.2455`, `B=1.5836<1.595`) and then answers the question the paper never
asks — *what cutoff `T` does the argument actually need?*

* With the paper's own (Rosser–Schoenfeld) constants, **`T ≈ 50` primes** already closes it — the
  paper's `10⁸` is ~7 orders of magnitude more than its own argument requires (it is inherited from
  Lichtman–Pomerance, where the computation served a different purpose).
* One certified kernel-clean `Real.log p` bound at 1e-9 costs **≈ 15 heartbeats, sub-second CPU, and
  is flat in precision** (`experiments/R1/LogCost.lean`, all 8 bounds axiom-clean, negative control
  fails as it should). So `π(T) × cost` is minutes, not CI-hours.

**So the finite check is not the constraint, under any adequate error model.** The Phase-0 analysis
of R1 (the 25-bit ceiling / 8.7·10⁸-digit denominator / 10¹²-step replay) described the cost of the
*paper's oversized* `T = 2·10⁹`, which we now know we never need.

**What R1 *did* surface — the live blocker, folded into R2/R3 below:** the cutoff is tiny only with an
`O(1/log²x)` (or honest `O(1/log x)`) bound on `μ_x`. The vendored Mertens gives `O(1/log x)` with
constant `≈ 9`, which alone forces `T ≈ 10¹⁵⁰`. But `9` is **≈ 55× too crude** — the true
`sup|μ_x−1|·log x ≈ 0.16`, and feasibility needs only `≲ 0.38`. The crudeness comes entirely from
`E₃.abs_le` routing through Mertens-2nd (`E₂p`) instead of bounding the product directly. **So the
real task is an *effective, honest* constant for the already-vendored `O(1/log x)` bound — bounded
work, strictly smaller than "Rosser–Schoenfeld from scratch".**

### 🟡 R2 — `e^γ` blocks the numerics, but R1 shows the bar is LOWER than feared.
Mathlib gives only `1/2 < γ < 2/3`, i.e. `e^γ ∈ (1.6487, 1.9477)` (width ~0.3); we need it tighter.
Every `μ_x` carries an `e^γ`, so the numeric verifications need it pinned down.

**But R1's A4 sweep resized this.** The finite check clears its margin with `e^γ` known to only
**~3 decimals (interval width `1e-3`)** — *not* the 6 decimals that motivated the (rejected) PNT
vendoring. Every `(e^γ width, log rel-err)` pair in the A4 grid passes the `margin ≥ 2×slack` bar,
the loosest being `(1e-3, 1e-6)`. So the requirement dropped from "6-decimal `e^γ`" to "close the
`0.3`-wide Mathlib interval to `~1e-3`" — a materially smaller task.

**The Phase-0 mitigation — "port PNT's `EulerMascheroniBounds.lean`, it's a drop-in fix" — is DEAD.**
On attempting it I traced the actual dependency closure:

```
EulerMascheroniBounds.lean  →  IEANTN/LogTables.lean  →  LeanCert.Tactic.IntervalAuto
                                                          → `interval_decide` → `native_decide`
                                                          → the `Lean.ofReduceBool` axiom
```

Every `log p` bound in `LogTables` is proved `by interval_decide`, and that tactic discharges its
Bool certificate with `native_decide` (no kernel fallback). So PNT's `hγ_lo`/`hγ_hi` are outside our
axiom set and are **unusable**. The Phase-0 audit's "sorry-free, Mathlib-only, drop-in" verdict was
**wrong on all three counts**, and it is corrected in `AUDIT.md` §4b.

**Revised mitigation (now the project's #1 infrastructure item):** build a **kernel-clean `log p`
tactic** on Mathlib's atanh series (`Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add`,
`Analysis/SpecialFunctions/Log/Deriv.lean:320, 342` — geometric convergence, residual arithmetic by
`norm_num`). Then re-derive `e^γ` using the *structure* of PNT's Euler–Maclaurin argument, which is
ordinary clean Lean — only its leaves were dirty. **This is original work, needs no permission, and
unblocks everything numeric.**

### 🟡 R3 — the effective `μ_x` bound. **R1 shrank this from "RS Thm 7" to "one honest constant".**
Rosser–Schoenfeld Theorem 7 (the paper's only explicit-prime-bound citation) is MISSING from Mathlib
and `sorry` in PNT; proving it *as stated* needs an effective zero-free region for `ζ`, realistically
multi-person-year. **But R1 shows we do not need it as stated, and not even its `O(1/log²x)` order.**

What the finite check actually needs beyond its cutoff `T` is `|μ_x − 1| ≤ C/log x` (order **1**) with
an honest `C ≲ 0.38`. The vendored `Mertens.E₃.bound` *already* proves the `O(1/log x)` order; what is
missing is an explicit small constant. The vendored `E₃.abs_le` yields `C ≈ 9` (55× too crude) only
because it detours through Mertens-2nd (`E₂p`). **The task is therefore: bound `E₃` (the product /
Mertens-3rd error) directly and extract an effective constant `≲ 0.38`.** That is bounded, Mathlib-only
work — the asymptotic is done; only the constant is open.
**Next experiment (named in the R1 report):** read `Mertens.E₃.abs_le`'s proof, extract or re-derive its
constant, and check it lands `≲ 0.38`. That single number flips the numerics verdict GREEN or RED.

### 🔴 R4 — Natural density does not exist in Mathlib, and it is structural.
The proof uses `d(L_a)` throughout and leans on *finite additivity of `d` over disjoint unions*.
Mathlib has only `schnirelmannDensity` (an infimum, not a limit; no additivity), and its own source
TODOs the gap twice.
**Mitigation:** don't build a density API. The `L_a` have an *explicit* closed-form density, and every
use is "these are disjoint, so densities add, total ≤ 1" — carryable by the explicit product plus
`ENNReal.tsum_biUnion`. **This is an architecture decision and must be made before `L_a` is written.**

### 🟡 R5 — `f(𝒫) > 1.595` is load-bearing; R1 quantified it and it rides on the same constant.
The `2 ∉ A` branch needs a certified lower bound on `f(𝒫)`. The Meissel–Mertens constant `M`
**cancels** in the tail identity `Σ_{p>X} 1/(p log p) = (1 − E(X))/log X + ∫_X^∞ E(t)/(t log²t) dt`
(AUDIT.md §6), so only a bound on the Mertens error `E` is needed. R1's `r1.py` computed the cutoffs:
with the **honest** constant, `X ≈ 11` primes; with an RS-strength (`O(1/log²x)`) bound, `X = 100`
(25 primes); with the **crude vendored** `O(1/log x)` constant (9), `X ≳ 10⁸`. **Same story as R3:
gated on the honest Mertens constant, and trivial once it exists.**

*(Honourable mention: PNT pins Lean `v4.31.0` against our `v4.32.0`, so it cannot be a Lake
dependency — everything from it must be **copied and ported**. Mechanical, but real work, and it needs
a licensing/attribution decision.)*

---

## 4. Proposed next milestone — **M1: "Elementary core, and de-risk the numerics"**

Two tracks, run in parallel. Track A is safe and builds momentum; Track B decides whether the project
is viable at all. **Track B is the one that matters.**

### Track B (the go/no-go — R1 has now run; items 1–2 are ANSWERED)
1. ✅ **DONE — the V1 trade-off is quantified** (`experiments/R1/`). Yes: with the paper's own
   constants an `X ≈ 50` cutoff already beats `f(𝒫)` (the paper's `10⁸` is ~7 orders oversized), and
   each certified log is cheap and precision-flat. R1's "10⁸ primes" framing is **retired**.
2. 🔄 **REFINED — the R3 mitigation is smaller than thought, and precisely specified.** R1 showed the
   finite check needs only an `O(1/log x)` `μ`-bound with an *honest* constant `C ≲ 0.38` (not RS's
   better order). The vendored `E₃.abs_le` gives `C ≈ 9`, 55× too crude, purely from detouring through
   Mertens-2nd. **Next experiment (named in the R1 report): extract/re-derive an effective constant
   for `Mertens.E₃` directly and check it lands `≲ 0.38`.** That single number is the real go/no-go.
3. **Decide the density architecture (R4)** before any `L_a` code is written.

### Track A (safe, parallel, no blockers)
4. **`P(a)` — largest prime factor.** New file `ErdosPrimitive/PrimeFactor.lean`: define via
   `Nat.primeFactors.sup id`, prove the API (`Prime`, `∣`, maximality, `a* = a/P(a)`).
   *No analytic input; nothing blocks this.*
5. **`L_a` and Lemma 2.1 (trichotomy) + Corollary 2.2.** Pure divisibility combinatorics, ~3 lines of
   maths in the paper. **This is the natural first real proof.**
6. **Lemma 4.1 (the Abel/rearrangement lemma).** Pure algebra, zero number theory.
7. **The `π/4` integral.** Self-contained; the audit says ~15–30 lines via the antiderivative
   `arctan ∘ √`. (The Riemann–Stieltjes limit around it is separate and harder — do the integral first.)
8. **Junk-value lemmas**: `erdosWeight 0 = 0`, `erdosWeight 1 = 0`, positivity for `n ≥ 2`.

**Explicitly out of scope for M1:** the paper's §5, §6, and Theorem 1.5 — they are *off the critical
path* for Theorem 1.2 (see the dependency graph in `references/paper_outline.md`). That is a large
scoping win; don't spend on them.

---

## 5. Known gaps in this Phase-0 deliverable (full disclosure)

* 🔴 **The blueprint has NEVER been successfully built — neither `pdf` nor `web`.** Be precise about
  what that means, because an earlier draft of this file overclaimed here and the claim did not
  survive checking:
  * `leanblueprint pdf` — **never run.** It needs `xelatex` + `latexmk`; this machine has **no TeX at
    all**. I did not install one: the disk was at **~3 GiB free (100% full)** and a TeX distribution
    (~1–4 GB) risked filling the user's boot disk. Declined deliberately.
  * `leanblueprint web` — **run, and it FAILED**, with
    `TypeError: unhashable type: 'definition'` (`plastexdepgraph/Packages/depgraph.py:292`, at
    `graph.nodes = set(nodes)`), on `plasTeX 3.1` + `plastexdepgraph 0.0.5`. Retried on Python 3.12
    and with plasTeX from git master: **same failure.**
  * **Leading hypothesis (UNCONFIRMED):** plasTeX shells out to TeX's `kpsewhich` to resolve
    `\input{...}` and has no filesystem fallback, so with **no TeX installed** the macro files never
    load, every theorem environment degrades to an `UnrecognizedMacro`, and those degraded nodes are
    unhashable — hence the crash. If that is right, the error means *missing TeX*, not broken LaTeX,
    and CI (which installs TeX Live) will work. **This is a hypothesis, not a finding.** It was not
    tested, because testing it requires the TeX install I declined.
  * **Therefore:** the blueprint LaTeX sources are plausible but **unvalidated**, and the CI blueprint
    job is **unexecuted**. First task for whoever has TeX: run `leanblueprint web`, then `pdf`, then
    `checkdecls` (which will confirm the ten `\lean{}` annotations point at real declarations —
    *also currently unverified*). Expect to iterate.
* **CI has never executed** (no git remote). Treat it as a first draft.
* **Disk.** `.lake` is **7.3 GB**. The machine is at 100%. Check `df -h` before any `cache get`.
* **One audit finding was initially wrong, and the correction is instructive.** I first recorded
  `tsum_subtype` as MISSING on the strength of `rg "theorem tsum_subtype"` returning nothing. It is
  **not** missing — it is *generated* by `@[to_additive]` from `tprod_subtype`, so the name never
  appears literally in the source. Caught by compiling a probe. **Grep proves existence but cannot
  prove absence**; this is now recorded in `CLAUDE.md`. The four load-bearing claims in `AUDIT.md` §1
  (`rfl` bridge, `tsum_subtype`, `ENNReal.tsum_mono_subtype`, junk values) are **machine-verified** —
  I compiled them, they are not grep artefacts.

---

## 6. Decisions I need from you

These are recorded as `-- DESIGN QUESTION:` markers in the source (`grep -rn 'DESIGN QUESTION' ErdosPrimitive/`).
The first two are the consequential ones.

1. ~~**May we copy Apache-2.0 source from PrimeNumberTheoremAnd?**~~ **ANSWERED: yes. DONE — but only
   half of it worked.**
   * ✅ **Mertens is vendored** (`ErdosPrimitive/Vendor/PNT/`), green on v4.32.0, axiom-clean. This
     gives us Mertens 1st/2nd/3rd *and* the explicit `E₂p.abs_le` that R5 depends on.
   * ❌ **`EulerMascheroniBounds.lean` had to be REJECTED** — it reaches `native_decide` through
     `LogTables` → `LeanCert`. My Phase-0 recommendation to "start with `EulerMascheroniBounds`" was
     based on a wrong dependency analysis. `e^γ` is still open; see R2.
2. **Confirm the `ℝ≥0∞`-primary / `ℝ`-corollary split** (`Defs.lean`, `erdosWeight`). Rationale: in
   `ℝ`, `tsum` of a divergent family is junk `0`, which would make the main theorem *vacuously true*
   for exactly the sets it is about. *(Recommendation: keep `ℝ≥0∞`.)*
3. **Keep the `2 ≤ a` clause in `IsPrimitive`?** It is *not* needed for soundness — the antichain
   condition alone admits only the extra sets `{0}` and `{1}`, both with `erdosSum = 0` — but it is
   faithful to the paper. *(Recommendation: keep.)*
4. ~~**`erdosConstant` over `Nat.Primes` vs `erdosSum {p | p.Prime}`.**~~ **RESOLVED — no decision
   needed.** `Nat.Primes` is *definitionally* `↥{p : ℕ | p.Prime}`, so
   `erdosConstant = erdosSum {p | p.Prime}` is closed by **`rfl`** (I compiled it). The two forms are
   interchangeable; the stub stays `sorry` only because Phase 0 attempts no proofs.
5. **`erdosWeightReal`** — I added this helper (not in your spec) purely so the `ℝ` corollary reads
   like mathematics. Say the word and I'll inline it.
6. **`erdosConstant_gt` target**: `8/5 = 1.60` is the weakest bound that suffices. Confirm we're not
   chasing `1.6366…` for its own sake.
