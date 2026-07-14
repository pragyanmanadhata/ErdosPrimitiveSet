# Vendored from PrimeNumberTheoremAnd (Apache-2.0)

Source: <https://github.com/AlexKontorovich/PrimeNumberTheoremAnd>
Commit: `6739793850d3eaa031e3543ed72d7f026f8080f5`
License: Apache-2.0 — full text in [`LICENSES/PrimeNumberTheoremAnd-LICENSE`](../../../LICENSES/PrimeNumberTheoremAnd-LICENSE)

Regenerate with:

```bash
python3 scripts/vendor_pnt.py /path/to/PrimeNumberTheoremAnd
```

**These files are machine-generated. Do not hand-edit them** — a re-vendor destroys your changes.
If something is wrong, it is wrong upstream: fix it there, then re-run the script.

## Why vendored instead of a Lake dependency

PNT+ pins `leanprover/lean4:v4.31.0`; we are on `v4.32.0`. Lake requires an exact toolchain
match, so depending on PNT+ would force us to **downgrade**. It also pulls four extra packages
(`LeanArchitect`, `checkdecls`, `leancert`, `PrimeCert`), one of which we specifically must avoid
(see below). Copying is the correct call, and Apache-2.0 permits it with attribution.

## What we took

| File | Upstream | Lines | What it gives us |
|---|---|---|---|
| `EulerMaclaurin.lean` | `PrimeNumberTheoremAnd/EulerMaclaurin.lean` | 79 | 1st-order Euler–Maclaurin, via Abel summation |
| `Mertens.lean` | `PrimeNumberTheoremAnd/IEANTN/Mertens.lean` | 2501 | **All three Mertens theorems** |

Headline results now available to us (namespace `Mertens`), **all verified axiom-clean**:

| Result | Declaration |
|---|---|
| Mertens 1st (prime form) | `Mertens.sum_log_prime_div_eq` |
| Mertens 2nd (prime form) | `Mertens.sum_prime_div_eq` |
| **Mertens 2nd, explicit error** ⭐ | `Mertens.E₂p.abs_le : 2 ≤ x → |E₂p x| ≤ (log 4 + 6 + E₁) / log x` |
| Mertens 3rd | `Mertens.E₃.bound''` |
| Mertens 3rd, `1/log²` error | `Mertens.E₃.bound'''` |

`E₂p.abs_le` is the load-bearing one: it is an *explicit, effective* Mertens 2nd error bound, and
per `AUDIT.md` §6 it is what turns the `f(𝒫) > 1.60` obligation from "sum 10¹⁰ primes" into
something finite and tractable.

## 🔴 What we deliberately did NOT take, and why

**`EulerMascheroniBounds.lean` and `IEANTN/LogTables.lean` are NOT vendored, despite being exactly
what we want (γ to six decimals, and a table of `log p` bounds).**

They are **not axiom-clean.** `LogTables.lean` proves every `log p` bound with the `interval_decide`
tactic from [LeanCert](https://github.com/alerad/leancert), and `interval_decide` discharges its
Bool certificate with **`native_decide`** (`LeanCert/Tactic/IntervalAuto/PointIneq.lean:99, 296,
350` — there is no kernel fallback). That introduces the `Lean.ofReduceBool` axiom, which:

* violates this project's hard constraint (axioms ⊆ `{propext, Classical.choice, Quot.sound}`), and
* is **irreversibly contaminating** — one use anywhere in a dependency chain taints every downstream
  theorem, including our final result.

`EulerMascheroniBounds.lean` imports `LogTables`, so its `hγ_lo` / `hγ_hi` inherit the contamination.

> ⚠️ The Phase-0 audit originally described these files as "sorry-free with Mathlib-only dependency
> closures — a drop-in fix". **That was wrong**, and it is exactly the sort of error that a
> `#print axioms` check exists to catch. `scripts/check_axioms.sh` now pins the four Mertens results
> above; if a future re-vendor drags LeanCert back in, that check fails.

**Consequence:** `e^γ` to 4+ decimal places remains an **open problem for this project** (risk R2).
Mathlib gives only `1/2 < γ < 2/3`. We will have to prove it ourselves, kernel-cleanly. The route
is not mysterious — `EulerMascheroniBounds.lean`'s *structure* (the Euler–Maclaurin sequences
`γ₁`, `γ₂`, `γ₃`, truncated at n = 16) is ordinary Lean and is fine; it is only the **leaf `log p`
bounds** that are dirty. Mathlib has the machinery to replace them kernel-cleanly:
`Real.sum_range_le_log_div` and `Real.log_div_le_sum_range_add`
(`Analysis/SpecialFunctions/Log/Deriv.lean:320, 342`) are the atanh series, with geometric
convergence, and `norm_num` can discharge the resulting rational arithmetic.

**That makes "a kernel-clean `log p` tactic" the single highest-leverage piece of infrastructure
this project can build** — it unblocks `e^γ`, and `e^γ` unblocks every numeric step in the paper.

## Local modifications (all mechanical — no mathematics changed)

1. **De-blueprinting.** Removed `import Architect`, 56 `@[blueprint ...]` attributes, and 1
   `blueprint_comment` command. Pure documentation metadata for *their* blueprint.
2. **Upstreaming.** Deleted PNT+'s `section IntegralTest` — it has since been **absorbed into
   Mathlib v4.32.0** (`Mathlib/Analysis/SumIntegralComparisons.lean`) and now collides with it.
   Two signature drifts fixed at the call sites: `AntitoneOn.summable_of_integrable` →
   `AntitoneOn.summable_of_integrableOn_Ioi_zero`, and `sum_range_le_integral`'s `N` became
   implicit. *(This is the PNT+ → Mathlib pipeline working as intended.)*
3. **Tactic drift.** `gcongr` on v4.32.0 now discharges the `0 ≤ Λ d` side goal itself, so the
   `· exact vonMangoldt_nonneg` bullets feeding it became "no goals to be solved". Removed.
