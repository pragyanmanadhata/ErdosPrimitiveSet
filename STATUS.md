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
| **`ErdosPrimitive/Vendor/PNT/`** | ✅ **NEW** — Mertens 1st/2nd/3rd vendored from PrimeNumberTheoremAnd (Apache-2.0), building green on v4.32.0, **`#print axioms` = `[propext, Classical.choice, Quot.sound]`**. Reproducible via `scripts/vendor_pnt.py`. |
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

### 🔴 R1 — The 10⁸-prime verification (V1) cannot be done. *Project-threatening.*
The paper licenses its constant `M = M_{2·10⁹} = 1.001…` by checking `μ_p < 1` for the first 10⁸ odd
primes. Kernel-checked, without `native_decide`, this is off by **six to nine orders of magnitude**,
and it is blocked *independently* by (a) `norm_num`'s documented ~25-bit primality ceiling (our primes
are ~31 bits), (b) the exact rational `∏(1−1/p)` having a ~**8.7·10⁸-digit** denominator, and (c) a
10¹⁰–10¹² step interval replay. **No engineering rescues this.**
**Mitigation:** restructure the mathematics so the finite range drops to ~10⁴–10⁵. There is
`1.6366 − 1.595 ≈ 0.04` of headroom in the final bound. **First experiment: quantify how much `1.595`
degrades as the verification range shrinks.** Costs a day; determines project viability.

### 🔴 R2 — `e^γ` blocks *every* numeric step. **The planned fix failed. This is now worse than R1's sibling — it is the live blocker.**
Mathlib gives only `1/2 < γ < 2/3`, i.e. `e^γ ∈ (1.6487, 1.9477)`; we need `1.7810724…`. Every `μ_x`
carries an `e^γ`, so V1–V5 are *all* unprovable — even "compute `μ_q` for the 46 primes below 199".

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

### 🔴 R3 — Rosser–Schoenfeld Theorem 7 exists nowhere.
It is the paper's *only* explicit-prime-bound input, and it is MISSING from Mathlib **and `sorry` in
PNT** (`Dusart.lean:705,716`). Proving it as stated needs an effective zero-free region for `ζ` —
realistically multi-person-year.
**Mitigation:** we likely don't need it *as stated*. Its only role is as an effective Mertens input,
and PNT's `E₂p.abs_le` is already an explicit, proved effective Mertens 2nd. Re-derive the paper's
`μ_x` bounds from that instead. **This needs mathematical validation before we commit to the plan.**

### 🔴 R4 — Natural density does not exist in Mathlib, and it is structural.
The proof uses `d(L_a)` throughout and leans on *finite additivity of `d` over disjoint unions*.
Mathlib has only `schnirelmannDensity` (an infimum, not a limit; no additivity), and its own source
TODOs the gap twice.
**Mitigation:** don't build a density API. The `L_a` have an *explicit* closed-form density, and every
use is "these are disjoint, so densities add, total ≤ 1" — carryable by the explicit product plus
`ENNReal.tsum_biUnion`. **This is an architecture decision and must be made before `L_a` is written.**

### 🟡 R5 — `f(𝒫) > 1.60` is load-bearing and not obtainable by summation.
The `2 ∉ A` branch of the main theorem needs it. Partial sums approach `f(𝒫)` only like
`f(𝒫) − 1/log X`, so clearing `1.60` by summing would need every prime past `7·10¹¹`.
**Mitigation — and a genuinely good one:** the Meissel–Mertens constant `M` **cancels** in the tail
identity `Σ_{p>X} 1/(p log p) = (1 − E(X))/log X + ∫_X^∞ E(t)/(t log²t) dt`. So we need only an
explicit bound on the Mertens error `E`, which PNT proves. With today's `O(1/log x)` error this needs
`X ≈ 2.2·10⁸` (~12M primes); **sharpening the error to `O(1/log²x)` drops it to `X ≈ 10⁴` — just 1229
primes.** That sharpening is the one genuinely new theorem to prove here.

*(Honourable mention: PNT pins Lean `v4.31.0` against our `v4.32.0`, so it cannot be a Lake
dependency — everything from it must be **copied and ported**. Mechanical, but real work, and it needs
a licensing/attribution decision.)*

---

## 4. Proposed next milestone — **M1: "Elementary core, and de-risk the numerics"**

Two tracks, run in parallel. Track A is safe and builds momentum; Track B decides whether the project
is viable at all. **Track B is the one that matters.**

### Track B (do this first — it is the go/no-go)
1. **Quantify the V1 trade-off** (⚠️ *pen and paper, not Lean*). Recompute `b_q`, `C₁`, `C₂` and the
   final bound as a function of the verification cutoff `X` in `M_X`. Produce a table: cutoff → final
   bound. **Question to answer: is there an `X ≤ 10⁵` for which the final bound still beats
   `f(𝒫)`?** If yes, R1 dissolves and the project is on. If no, we need a different idea, and we
   should know that now rather than in six months.
2. **Validate the R3 mitigation on paper**: can the paper's `μ_x` bounds be re-derived from PNT's
   `E₂p.abs_le` instead of Rosser–Schoenfeld Thm 7, without losing too much?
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
