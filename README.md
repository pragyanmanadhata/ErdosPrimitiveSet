# ErdosPrimitive

A Lean 4 formalization of

> J. D. Lichtman, **A proof of the Erdős primitive set conjecture**, [arXiv:2202.02384](https://arxiv.org/abs/2202.02384).

A set of integers `> 1` is **primitive** if no member divides another. Erdős proved in 1935 that

$$f(A) \;=\; \sum_{a \in A} \frac{1}{a \log a}$$

is uniformly bounded over all primitive sets `A`, and later asked whether the supremum is attained by
the primes. Lichtman proved that it is. **That is the target of this project.**

## The statement

```lean
theorem erdos_primitive (A : Set ℕ) (hA : IsPrimitive A) : erdosSum A ≤ erdosConstant
```

with (in [`ErdosPrimitive/Defs.lean`](ErdosPrimitive/Defs.lean))

```lean
def IsPrimitive (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 2 ≤ a) ∧ ∀ ⦃a b⦄, a ∈ A → b ∈ A → a ∣ b → a = b

noncomputable def erdosWeight (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) * Real.log n))
noncomputable def erdosSum (A : Set ℕ) : ℝ≥0∞ := ∑' a : A, erdosWeight (a : ℕ)
noncomputable def erdosConstant : ℝ≥0∞ := ∑' p : Nat.Primes, erdosWeight (p : ℕ)
```

Sums are valued in `ℝ≥0∞`, not `ℝ`. This is deliberate and load-bearing: in `ℝ`, `tsum` of a
divergent family is the junk value `0`, which would make the theorem *vacuously true* for precisely
the sets it is about. In `ℝ≥0∞` a divergent sum is `⊤`, so the inequality genuinely implies
convergence — and thereby *subsumes* Erdős's 1935 boundedness theorem rather than assuming it. The
reasoning is written out in full in the `erdosWeight` docstring.

## Status

**Phase 0 complete: scaffold, target statement, dependency audit. No proofs attempted yet.**

The build is green (zero errors). There are **8 `sorry`s**, all in
[`ErdosPrimitive/Main.lean`](ErdosPrimitive/Main.lean), which is the only file permitted to contain
them; `scripts/count_sorries.sh` enforces that.

| Document | What it is |
|---|---|
| [`STATUS.md`](STATUS.md) | Where we are, the top 5 risks, the proposed next milestone, and open questions for the maintainer |
| [`AUDIT.md`](AUDIT.md) | Every ingredient the proof needs, marked EXISTS / PARTIAL / MISSING, verified against the pinned Mathlib source with `file:line` |
| [`references/paper_outline.md`](references/paper_outline.md) | Every numbered result in the paper, its dependencies, and **every** explicit constant, Mertens estimate, and finite numerical verification |
| [`CLAUDE.md`](CLAUDE.md) | Project conventions — read before contributing |
| [`ErdosPrimitive/Vendor/PNT/`](ErdosPrimitive/Vendor/PNT/) | **Mertens' theorems**, vendored from PrimeNumberTheoremAnd (Apache-2.0) — and a note on what we had to *reject* |

## Vendored: Mertens' theorems

Mathlib has **no** Mertens theorem of any kind. [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
proves all three, and is Apache-2.0 — but it pins Lean `v4.31.0` against our `v4.32.0`, so Lake
cannot depend on it. We therefore **copy**, reproducibly, via `scripts/vendor_pnt.py`:

| Result | Declaration |
|---|---|
| Mertens 1st (prime form) | `Mertens.sum_log_prime_div_eq` |
| Mertens 2nd (prime form) | `Mertens.sum_prime_div_eq` |
| **Mertens 2nd, explicit error** | `Mertens.E₂p.abs_le` |
| Mertens 3rd (+ `1/log²` error) | `Mertens.E₃.bound''`, `Mertens.E₃.bound'''` |

All verified `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

⚠️ We **rejected** PNT's Euler–Mascheroni bounds (`γ` to six decimals), despite badly wanting them:
they reach `native_decide` two imports away, via LeanCert's `interval_decide` tactic, which would
inject `Lean.ofReduceBool` and irreversibly contaminate the final theorem. **`e^γ` to 4+ decimal
places is therefore still an open problem for this project**, and building a kernel-clean `log p`
tactic is the next piece of infrastructure. See [`ErdosPrimitive/Vendor/PNT/README.md`](ErdosPrimitive/Vendor/PNT/README.md).

**The headline risk:** the paper licenses a constant by verifying `μ_p < 1` for the first **10⁸ odd
primes**. Kernel-checked, without `native_decide`, that is not merely hard — it is *impossible*, by
six to nine orders of magnitude. The mathematics must be restructured so the finite range collapses
to ~10⁴–10⁵. See `STATUS.md` §3.

## Build

```bash
lake exe cache get     # fetch Mathlib oleans (~7 GB unpacked — check `df -h` first)
lake build             # green = zero errors; `sorry` warnings are expected
```

Requires Lean `v4.32.0` (pinned in `lean-toolchain`) and Mathlib release tag `v4.32.0`
(pinned in `lakefile.toml`; exact revisions in the committed `lake-manifest.json`).

```bash
./scripts/count_sorries.sh    # no sorry outside the designated stubs
./scripts/check_axioms.sh     # axioms ⊆ {propext, Classical.choice, Quot.sound}
```

`check_axioms.sh` is the completion tripwire: it currently reports `sorryAx`, and will say
`The proof is COMPLETE and axiom-clean` on the day it doesn't.

## Blueprint

[`blueprint/`](blueprint/) holds a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
LaTeX statement of the proof, keeping the informal argument and the Lean code in sync.

```bash
python3 -m venv .venv && ./.venv/bin/pip install -r blueprint/requirements.txt
PATH="$PWD/.venv/bin:$PATH" leanblueprint pdf     # needs xelatex + latexmk
PATH="$PWD/.venv/bin:$PATH" leanblueprint web     # dependency graph
```

⚠️ **A TeX installation is required even for `leanblueprint web`** — plasTeX shells out to TeX's
`kpsewhich` to resolve `\input{...}`. Without TeX you get
`TypeError: unhashable type: 'definition'`, which means *missing TeX*, not broken LaTeX.
See `STATUS.md` §5.

## Constraints

1. **No `sorry`** outside the designated stubs (`ErdosPrimitive/Main.lean`).
2. **No new axioms.** The finished theorem must depend on exactly
   `[propext, Classical.choice, Quot.sound]`.
3. **No `native_decide`** — it introduces `Lean.ofReduceBool` and moves trust into the compiler.
4. **No Lake dependency beyond Mathlib** without a maintainer decision.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)) — matching Mathlib.
