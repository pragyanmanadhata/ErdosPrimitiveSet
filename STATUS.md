# STATUS — Phase 0/1: foundations proved; numerics blocked (R2 = RED)

**Phase:** 0 complete; Mertens vendored; analytic R2 verdict **RED**; **Phase-1 elementary core
substantially built — 42 proved declarations across 5 files (incl. Lemma 2.1, the trichotomy, and
the π/4 integral), all build green + axiom-clean.**
**The main theorem is not — and cannot be, this session — finished:** it is gated on the R3 blocker
(an effective, axiom-clean `θ/ψ≈x` estimate that neither Mathlib nor an axiom-clean PNT+ supplies;
see risk R3), and the full formalization is multi-year scope. Progress is being made on the parts
that are *not* blocked by R3.

### Phase-1 proved so far (all 0-sorry, build green, axiom footprint `[propext, Classical.choice, Quot.sound]`)

| # | Result | File | Paper |
|---|---|---|---|
| 1 | `erdosWeight` junk-values / positivity / `ne_top` / `eq_zero_iff`; **`erdosSum_mono`** (monotone in the index set, no summability hypothesis), `erdosSum_empty` | `Basic.lean` | §1 defs |
| 2 | **Largest prime factor `P(a)`** (Mathlib had none): full API + monotone-under-`∣` + `a* = a/P(a)` | `PrimeFactor.lean` | §1 notation |
| 3 | **Lemma 4.1** — the Abel/"mass" rearrangement inequality (+ `abel_id`) | `Combinatorics.lean` | Lem 4.1 |
| 4 | **The `π/4` integral** `∫₀¹ dv/(2√v(1+v)) = π/4` (+ antiderivative, + singular integrability) | `Integral.lean` | Prop 4.2 |
| 5 | **Lemma 2.1 (the trichotomy)** + `L_a` (`LMul`) + the crux `dvd_or_dvd_of_rough` + **Cor 2.2** + `L_a⊆L_{a'}↔a∈L_{a'}` + set-trichotomy + **L-divisibility transitivity** + `IsLPrimitive` + Cor 2.2 for L-primitive sets | `LMultiples.lean` | Lem 2.1, Cor 2.2, Def 1.6 |
| 6 | **`erdosSum` countable additivity** over a disjoint union; the **least-prime-factor partition `f(A)=∑_p f(A_p)`** (`erdosSum_eq_tsum_minFac`) | `Basic.lean` | §2 |
| 7 | **`IsPrimitive` facts**: members `≥2`, the antichain property, "`2∈A` ⟹ all others odd", and `A_2={2}` (`minFac_fiber_two`) — the structural base of the `2∈A` branch | `Basic.lean` | Thm 1.2 |
| 8 | Resolved the `rfl` index-type bridge stub (`erdosConstant = erdosSum {p | p.Prime}`) — **sorries 8 → 7** | `Main.lean` | — |

**42 proved declarations, 0 sorries outside `Main.lean`, all axiom-clean.** These are the parts of
chapters A (basics), B (the integral), C (rearrangement), the whole of §2's L-multiple theory, and the
`f(A)=∑_p f(A_p)` decomposition — everything that does **not** depend on the R3-blocked numerics or the
R4 density-architecture decision. What remains is gated on those (see §3): the effective `μ_x` bound
(R3) and the density functional / Prop 3.3 / §4 assembly. **Host build times degraded to ~50 min
(memory-bound) during this phase**, which is the practical brake on further elementary additions.

---

## 1. What exists

| Item | State |
|---|---|
| Lean project, Lean `v4.32.0` + Mathlib **release tag `v4.32.0`** | ✅ pinned, `lake-manifest.json` committed |
| `lake exe cache get` + `lake build` | ✅ **green — zero errors** (8662 jobs), **7** `sorry` warnings (all in `Main.lean`; all other files sorry-free) |
| `ErdosPrimitive/Defs.lean` | ✅ definitions only, **no sorries**, design rationale in docstrings |
| **`ErdosPrimitive/Basic.lean`** | ✅ **PROVED (0 sorries).** `erdosWeight` junk-values/positivity/`ne_top`, `erdosSum_mono` (monotone in the index set, no summability hyp — the ℝ≥0∞ payoff), `erdosSum_empty`. |
| **`ErdosPrimitive/PrimeFactor.lean`** | ✅ **PROVED (0 sorries).** Largest prime factor `P(a) = maxPrimeFac` (Mathlib had none): `_mem/_prime/_dvd/_pos`, maximality, `P(p)=p`, and `a* = astar` with `astar_mul_maxPrimeFac`, `astar_lt`. |
| **`ErdosPrimitive/Combinatorics.lean`** | ✅ **PROVED (0 sorries).** Lichtman **Lemma 4.1** (`mass_lemma`, the Abel/rearrangement inequality) via the summation-by-parts identity `abel_id`. Pure algebra; the rearrangement engine of Prop 4.2. |
| **`ErdosPrimitive/Integral.lean`** | ✅ **PROVED (0 sorries), machine axiom-clean.** The **`π/4` integral** `∫₀¹ dv/(2√v(1+v)) = π/4` (`integral_arctan_sqrt_deriv`, Lichtman **Prop 4.2** core) + antiderivative `hasDerivAt_arctan_sqrt` + the singular-integrand integrability. |
| **`ErdosPrimitive/LMultiples.lean`** | ✅ **PROVED (0 sorries), machine axiom-clean.** `L_a` (`LMul`), **Lemma 2.1 (trichotomy)** via the divisibility crux `dvd_or_dvd_of_rough`, `P`-monotone-under-dvd, `L_a ⊆ L_{a'} ↔ a ∈ L_{a'}`, set-form trichotomy, and **Cor 2.2** (`lmul_inter_subset_zero`). |
| `ErdosPrimitive/Main.lean` | ✅ target + **6** side statements `sorry` (the designated stubs); the `rfl` index-type bridge is now **proved**. |
| `references/arxiv-2202.02384/EPSC15.tex` + `paper_outline.md` | ✅ arXiv LaTeX source (**sha256-verified byte-identical to the e-print**) + full statement/constant inventory |
| `AUDIT.md` | ✅ every ingredient EXISTS / PARTIAL / MISSING, source-verified with `file:line` |
| `scripts/count_sorries.sh` | ✅ enforces "no sorry outside designated stubs"; **positive + negative tested** |
| `scripts/check_axioms.sh` | ✅ tripwire for `[propext, Classical.choice, Quot.sound]` |
| `.github/workflows/ci.yml` | ⚠️ written, **never executed** (no remote yet) |
| `blueprint/` | 🔴 sources written, but **NEITHER `leanblueprint web` NOR `pdf` has ever run successfully** — see §5. Do not trust the blueprint until this is fixed. |
| **`ErdosPrimitive/Vendor/PNT/`** | ✅ Mertens 1st/2nd/3rd vendored from PrimeNumberTheoremAnd (Apache-2.0), building green on v4.32.0, **`#print axioms` = `[propext, Classical.choice, Quot.sound]`**. Reproducible via `scripts/vendor_pnt.py`. |
| **`experiments/R1/`** | ✅ Go/no-go probe for verified numerics. Its log-cost measurement survives; its claimed paper reproduction and \(C\lesssim0.38\) target are corrected by R2 below. |
| **`experiments/R2/`** | 🔴 **Analytic go/no-go completed (all 5 parts).** `r2.py` (audit/routes) + `r2_part0.py` (convention/ladder), both intervals-checked. Pins the strict/non-strict convention; re-derives the requirement at **both** targets (`C*=0.0493` strict Thm-4.4, `0.314` close-conjecture); audits the vendor (`E₃` witness `13.00`, not `9`); shows all in-tree routes are order-1 with `C≥2.14`; and surveys PNT+ (every effective bound `sorry` or `native_decide`). **RED at both targets.** |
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
| **`e^γ` to 4+ dp** | 🔴 **STILL MISSING.** Mathlib gives only `e^γ ∈ (1.65, 1.95)`; PNT's bounds are `native_decide`-contaminated and were **rejected**. See risk R2 below (distinct from Experiment R2). |
| **Rosser–Schoenfeld Thm 7** | 🔴 MISSING in Mathlib **and `sorry` in PNT** |
| `log p` for `p ≥ 7` | 🟡 MISSING; atanh machinery exists. Build a kernel-clean tactic if R3 gains an analytic input; it then unblocks `e^γ`. |
| Interval arithmetic (`girving/interval`) | ⚪ **UNVERIFIED** — could not confirm its Lean version or whether its tactics use `native_decide`. Do not plan around it without a hands-on trial. |
| **V1: `μ_p < 1` finite prefix** | 🔴 Original \(10^8\) scale is impossible; R2's faithful \(10^5\) handoff is \(9592\) primes and only conditionally plausible. |

---

## 3. Top 5 risks

### ✅ R1 — finite-cost fear retired, but its analytic target was corrected by R2.
Full write-up in [`experiments/R1/report.md`](experiments/R1/report.md); the independent correction is
[`experiments/R2/report.md`](experiments/R2/report.md).

R1 correctly established that one kernel-clean `Real.log p` bound is cheap in its probe (15 reported
heartbeats per one-sided bound), and that the paper's \(10^8\)-prime cutoff is a tunable precision
choice rather than a logical requirement. That part survives.

Three R1 conclusions do **not** survive the independent TeX re-derivation:

* Its “paper reproduction” used a sharper suffix minimum and obtained \(C_2=0.24548\), whereas the
  TeX prints \(C_2=0.251135\). The sanity check only tested \(B<1.5955\), so it did not detect this.
* It identified the strict paper product \(\prod_{p<x}\) with vendored \(E_3\)'s
  \(\prod_{p\le x}\). The identity fails at primes; a left-limit transfer repairs it.
* Its \(C\lesssim0.38\) target bypassed Theorem 4.4's \(1.60\) endpoint and compared with an
  uncertified \(f(\mathcal P)\approx1.6366\). At \(T=10^6\) the actual rerouted ceiling is only
  \(0.3765352\), and \(C=0.38\) already fails. The unchanged chain's ceiling is \(0.0591523\) there,
  or **\(0.0492936\) at R1's declared \(T=10^5\) feasibility bar**.

The finite fleet remains secondary, but it is not automatically “minutes”: R1 also showed that its
15-heartbeat counter under-measures kernel checking, and it never ran a large fleet end to end.

### 🟡 R2 — `e^γ` remains missing, but it is downstream of RED risk R3.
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

**Revised mitigation (only after the R3 analytic blocker is resolved):** build a **kernel-clean `log p`
tactic** on Mathlib's atanh series (`Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add`,
`Analysis/SpecialFunctions/Log/Deriv.lean:320, 342` — geometric convergence, residual arithmetic by
`norm_num`). Then re-derive `e^γ` using the *structure* of PNT's Euler–Maclaurin argument, which is
ordinary clean Lean — only its leaves were dirty. This is original work and needs no permission, but
it no longer determines viability: R3 does.

### 🔴 R3 — effective `μ_x` bound: **R2 completed (all 5 parts), verdict RED, robust to target.**
Full derivation: [`experiments/R2/report.md`](experiments/R2/report.md); checkers `r2.py`
(audit/routes) + `r2_part0.py` (convention/ladder), both ending `ALL OUTWARD-ROUNDED ASSERTIONS
PASSED`.

**Convention pinned (Part 0).** The paper's `μ_x` is `∏_{p<x}` (strict); the vendored `E₃` gives
`ν_x = ∏_{p≤⌊x⌋}` (non-strict), `μ_q = ν_q·q/(q-1)`. On the **M-side** (sup over reals) the two
**agree** (left-limit transfer, no constant loss); only the **m_q-side** (inf over primes) differs by
`p/(p-1)`. The honest achievable constant at `x1=10⁵` is `≈0.0045` in both conventions — far *below*
the requirement — so the verdict is about **provability, not the truth**. (This also corrects R1's
"honest 0.16": the true sup over reals is `0.404` at `x=7⁺`, in both conventions.)

**RED holds at BOTH defensible targets (Part 1 ladder).** With `B₀ = 1.5931787` (paper-faithful):
* reproduce Thm 4.4 (`f(A)<1.60`): `C* = 0.04929` (order-1) at `x1=10⁵`;
* close the conjecture (`f(A)<f(P)=1.6366`): `C* = 0.31378`; the mission's/R1's `0.38` is this target
  at the `π(T)≤10⁵` boundary (`0.384`), with R1's tightened `B₀≈1.584`. Order-2 break-even is `D≤5.4`
  (RS's `1/2` is ~11× tighter than needed).

**No in-tree route reaches even the loose target** (all order-1 with large constants; none reaches
order-2):
* direct `E₂p.abs_le`: `C=13.65` at `10⁵` (order-1 limit `9.00`);
* best tightened route (a), finite `E₁` through `10⁴`: `C=2.355` (limit `2.14`) — **5.6× over the
  loose break-even, 44× over the strict `C*`**;
* `E₃.abs_le`'s literal witness is `13.003` (not `9`, which is only the `E₂p` coefficient);
* threshold trade (route c) needs `~e^502` primes.

**Route (a) cancellation, precisely blocked (Part 3a).** The `E'`-cancellation identity holds exactly
(`E₂p = δ/log x − ∫δ/(t log²t)`, `δ = E₁p+E'`), but the tree has **no** effective `δ`-bound and **not
even a statement that `E₁p` converges** — only `E₁p.le/ge` (crude) and `E₁p.bounded : ∃c` (ineffective).
That absence is the finding.

**PNT+ survey, RED (Part 3b).** Surveyed the fresh clone (HEAD `2ee1aa2`, now v4.32.0). Every
*effective* prime-counting result is unusable: `Dusart.theorem_5_9a` (exactly the effective Mertens-3rd
we want, `|E|≤0.2/log³x`) is `sorry`; `FKS2.corollary_23_all` (the HEAD headline) is **`sorryAx` per its
own docstring** (rests on 12 "trusted numerical" `sorry`s); `Kadiri` (LeanCert-free) has 15 sorries;
the 0-sorry effective `Chebyshev` routes through `LeanCert`→`native_decide`. **Same pattern as the
Phase-2 `e^γ` rejection, one level up.**

**Smallest missing input (the chapter-E spec):** an effective, axiom-clean bound `|μ_x−1| ≤ D/log²x`
with `D≲5.4` (loose) / `≲0.55` (strict) — equivalently `Dusart.theorem_5_9a` (`D'=0.2`, currently
`sorry`) or RS Thm 7 (`D=0.5`). Reduces to an effective `θ(x)/ψ(x)≈x` with a small constant, which
Mathlib lacks (only `θ≤x log4`) and PNT+ has only as `sorry`/`native_decide`. **This is a sub-project,
not a lemma; do not schedule chapter-E engineering before it.**

### 🔴 R4 — Natural density does not exist in Mathlib, and it is structural.
The proof uses `d(L_a)` throughout and leans on *finite additivity of `d` over disjoint unions*.
Mathlib has only `schnirelmannDensity` (an infimum, not a limit; no additivity), and its own source
TODOs the gap twice.
**Mitigation:** don't build a density API. The `L_a` have an *explicit* closed-form density, and every
use is "these are disjoint, so densities add, total ≤ 1" — carryable by the explicit product plus
`ENNReal.tsum_biUnion`. **This is an architecture decision and must be made before `L_a` is written.**

### 🟡 R5 — `f(𝒫) > 1.60` remains a separate load-bearing numeric leaf.
The `2 ∉ A` branch needs a certified lower bound on `f(𝒫)`. The Meissel–Mertens constant `M`
**cancels** in the Abel-tail identity, so an explicit \(E_{2p}\) bound suffices.

Do not reuse R1's “honest \(0.16\)” row here without a new proof: R2 showed that its empirical product
constant was neither derived from `E₂p.abs_le` nor sufficient for the unchanged product chain. A
future \(E_{2p}\) improvement of the RED-spec size would solve both risks, but a direct \(E_3\)
product bound alone would **not** certify the prime-sum tail. The existing vendored coefficient
\(9.002728\) still implies a large finite prefix; this leaf should be re-costed only after R3 gains
new analytic input.

*(Honourable mention: PNT pins Lean `v4.31.0` against our `v4.32.0`, so it cannot be a Lake
dependency — everything from it must be **copied and ported**. Mechanical, but real work, and it needs
a licensing/attribution decision.)*

---

## 4. Proposed next milestone — **M1: "Elementary core, and de-risk the numerics"**

Two tracks, run in parallel. Track A is safe and builds momentum; Track B decides whether the project
is viable at all. **Track B is the one that matters.**

### Track B (go/no-go — R1 and R2 have now run)
1. ✅ **DONE — the V1 trade-off is quantified**, with an R2 correction. The \(10^8\)-prime cutoff is
   not intrinsic. Under the paper's external RS bound, preserving the unchanged \(1.60\) chain needs
   a handoff near \(49\,339\), not R1's rerouted “50”; this is still only about \(10^4\) log
   certificates rather than \(10^8\).
2. 🔴 **DONE — R2 verdict RED, robust to target and confirmed by the PNT+ survey.** Best in-tree
   route gives `C=2.36` vs `C*=0.0493` (strict) / `0.314` (close-conjecture) — RED either way. The
   survey of the *rest* of PNT+ (FKS2/Kadiri/Dusart/Buthe) found **no** axiom-clean effective bound:
   every one is `sorry` (incl. `Dusart.theorem_5_9a`, the exact bound we want) or `native_decide`.
   Do **not** begin chapter-E proof engineering until a new effective `E₂p`/`E₃` input exists.
   **Next concrete step:** decide whether to (i) formalise an effective `θ/ψ≈x` estimate from scratch
   (the `Dusart 5.9a`/RS sub-project — large), or (ii) reshape the paper's chain to tolerate an
   order-1 constant near `2.14` (unlikely — the ladder shows order-1 needs `≲0.38`). Both are real
   decisions for the maintainer.
3. **Decide the density architecture (R4)** before any `L_a` code is written.

### Track A (safe, parallel, no blockers — real proofs, unblocked by R3)
4. ✅ **DONE — `P(a)` largest prime factor** (`ErdosPrimitive/PrimeFactor.lean`, via
   `Nat.primeFactors.max'`; the `sup id` route needed a sup↔max' bridge, so `max'` was cleaner) —
   full API + `a*`, 0 sorries.
5. ✅ **DONE — junk-value + positivity + monotonicity** (`ErdosPrimitive/Basic.lean`), 0 sorries.
6. **`L_a` and Lemma 2.1 (trichotomy) + Corollary 2.2.** Pure divisibility combinatorics. *Note the
   trichotomy proof step "`b,b'>1` ⟹ `b∣b'` or `b'∣b`" is not a one-liner — it needs careful
   prime-factorisation reasoning; budget iterations.* Also settle R4 (density) first (line 3).
7. **Lemma 4.1 (Abel/rearrangement).** Pure algebra; plan: `Finset.sum_range_by_parts` + telescoping
   (`Finset.sum_range_sub`) + `Finset.sum_nonneg`. Reusable but downstream of the R3-blocked Prop 4.2.
8. **The `π/4` integral.** Self-contained; recipe in `experiments/R1/report.md` (antiderivative
   `arctan ∘ √`, `integral_eq_sub_of_hasDerivAt_of_le`). The endpoint-singularity integrability is the
   fiddly part.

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
6. **`erdosConstant_gt` target**: R2 confirms that `8/5 = 1.60` is the correct faithful endpoint.
   The former \(C\approx0.38\) claim came from chasing the uncertified \(1.6366\ldots\) decimal and
   bypassing Theorem 4.4. *(Recommendation: keep `8/5`.)*
