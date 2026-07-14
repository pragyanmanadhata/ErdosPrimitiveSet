# CLAUDE.md — project conventions for `ErdosPrimitive`

Read this **before touching anything**. It records decisions that are expensive to rediscover.

## What this project is

A Lean 4 formalization of

> J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, arXiv:2202.02384.

**Target:** `ErdosPrimitive.erdos_primitive` in `ErdosPrimitive/Main.lean`:
`IsPrimitive A → erdosSum A ≤ erdosConstant`.

This is a **long-running, multi-session** effort. Phase 0 (scaffold + target statement +
dependency audit) is done. See `STATUS.md` for where we are and what is next; `AUDIT.md` for
what Mathlib does and does not give us; `references/paper_outline.md` for the paper's structure.

## Hard constraints (do not violate; ask first)

1. **No `sorry` outside designated stubs.** Today the only file permitted to contain `sorry` is
   `ErdosPrimitive/Main.lean`. `scripts/count_sorries.sh` enforces this and CI runs it.
   When you *add* a stub file, add it to `ALLOWED_SORRY_FILES` in that script — deliberately,
   not reflexively.
2. **No new axioms.** The finished theorem must depend on exactly
   `[propext, Classical.choice, Quot.sound]`. `scripts/check_axioms.sh` is the tripwire.
   Never write `axiom foo : ...` to paper over a gap; write a `sorry` in a designated stub
   instead — a `sorry` is *visible* to the axiom check, an `axiom` is a silent lie.
3. **No `native_decide`.** It moves trust into the compiler and an unverified evaluator, and it
   would silently add `Lean.ofReduceBool` to the axiom footprint. Plain `decide` (kernel
   reduction) and `norm_num` are fine. This constraint materially shapes the numerics strategy —
   see `AUDIT.md`.
4. **No dependency beyond Mathlib without asking.** `lakefile.toml` requires Mathlib and
   nothing else. PrimeNumberTheoremAnd is *audited* (it is Apache-2.0) but **not** depended on.
   Adding it, or `girving/interval`, or anything else, is a decision for the maintainer.
5. **Never work from memory about Mathlib.** Mathlib renames things constantly and model
   training data is stale. Every declaration name you rely on must be confirmed by grepping the
   pinned source, or by getting it to compile. This rule exists because it was violated during
   Phase 0 and produced plausible-but-wrong names (see "Provenance" below).

## Toolchain / Mathlib pin

| | |
|---|---|
| Lean | `leanprover/lean4:v4.32.0` (`lean-toolchain`) |
| Mathlib | **release tag `v4.32.0`**, commit `81a5d257c8e410db227a6665ed08f64fea08e997` |
| Pinned in | `lakefile.toml` (`rev = "v4.32.0"`) + `lake-manifest.json` (exact revs) |

We pin to a **stable Mathlib release tag**, not `main`, because:
* `lake exe cache get` reliably has prebuilt oleans for a release tag;
* CI and every future session get a bit-identical dependency set;
* we are not chasing a moving API for a multi-month proof.

Mathlib `v4.32.0`'s own `lean-toolchain` is `leanprover/lean4:v4.32.0`, so the two agree exactly.

**To bump Mathlib** (do this deliberately, not casually): change `rev` in `lakefile.toml` *and*
`lean-toolchain` to the matching release, then `lake update && lake exe cache get && lake build`.
Expect breakage; budget for it. `lake-manifest.json` **is committed** — that is what makes the
build reproducible.

## Build

```bash
lake exe cache get     # fetch Mathlib oleans (~7 GB unpacked; do this first, always)
lake build             # must be GREEN: zero errors (sorry warnings are expected & allowed)
```

`lake build` takes **several minutes** even when cached, because `ErdosPrimitive/Defs.lean` does
`import Mathlib` (the whole library). That is a deliberate Phase-0 choice — we did not yet know
which modules we need. **Phase 1 should narrow the imports** once `AUDIT.md` has settled the
dependency list; that will cut build times a lot.

⚠️ **Disk.** The `.lake` directory is ~7 GB. The dev machine was at 99% full during Phase 0.
Check `df -h` before a `cache get`.

## Layout

```
ErdosPrimitive/Defs.lean    definitions ONLY (no proofs, no sorries)
ErdosPrimitive/Main.lean    target statement + side statements -- ALL sorry (the designated stubs)
ErdosPrimitive.lean         root module, imports the above
AUDIT.md                    Mathlib/PNT+ dependency audit: EXISTS / PARTIAL / MISSING
STATUS.md                   where we are, risks, next milestone
references/                 the arXiv LaTeX source + the paper outline
blueprint/                  leanblueprint (LaTeX -> PDF/web), tracks proof progress
scripts/count_sorries.sh    enforces constraint (1)
scripts/check_axioms.sh     enforces constraints (2) and (3)
```

## Mathematical conventions

Paper ↔ Lean:

| paper | Lean | note |
|---|---|---|
| `f(a) = 1/(a log a)` | `erdosWeight a : ℝ≥0∞` | `= 0` at `a = 0, 1` (junk values; see `Defs.lean`) |
| `f(A)` | `erdosSum A : ℝ≥0∞` | `∑' a : A, erdosWeight a` |
| `f(𝒫) = 1.6366…` | `erdosConstant : ℝ≥0∞` | `∑' p : Nat.Primes, erdosWeight p` |
| `A` primitive | `IsPrimitive A` | `(∀ a ∈ A, 2 ≤ a) ∧ antichain under `∣`` |
| `P(a)` | *(not yet defined)* | largest prime factor — **Mathlib has no such function**; see `AUDIT.md` |
| `p(a)` | `Nat.minFac a` | smallest prime factor |
| `μ_x = e^γ log x ∏_{p<x}(1−1/p)` | *(not yet defined)* | the heart of the numerics |
| `L_a` | *(not yet defined)* | L-multiples; eq. (1.5) |

**Everything is `ℝ≥0∞`-valued, not `ℝ`.** The reasoning is written out at length in the
`erdosWeight` docstring in `Defs.lean` — read it before proposing a change. The short version:
in `ℝ`, `tsum` of a divergent family is junk `0`, which would make the main theorem *vacuously
true*. In `ℝ≥0∞` divergence is `⊤` and the statement genuinely implies convergence.

## `-- DESIGN QUESTION:` markers

Open choices that the *maintainer* must settle are marked with a `-- DESIGN QUESTION:` comment
in the source. **Do not silently resolve them.** Grep for them:

```bash
grep -rn 'DESIGN QUESTION' ErdosPrimitive/
```

If you resolve one, delete the marker and record the decision in this file.

## Working style for future sessions

* **Grep, don't recall.** `rg -n --type lean 'theorem foo' .lake/packages/mathlib/Mathlib`.
  Or use loogle — but loogle indexes Mathlib *master*, so confirm anything it suggests against
  our pinned tree before relying on it.
* **The compiler is the arbiter.** A name is real when `lake build` accepts it.
* ⚠️ **Grep proves existence; it CANNOT prove absence.** This bit us in Phase 0. A large family of
  Mathlib lemmas is *generated* by `@[to_additive]` from a multiplicative original, so the additive
  name **never appears literally in the source**. `rg "theorem tsum_subtype"` returns nothing, yet
  `tsum_subtype` exists and elaborates fine (it is generated from `tprod_subtype`). The Phase-0 audit
  recorded it as MISSING on the strength of a grep and was wrong.
  **Before you write MISSING anywhere, try to elaborate the name in a probe file:**
  ```bash
  echo 'import Mathlib
  #check @tsum_subtype' > /tmp/probe.lean && lake env lean /tmp/probe.lean
  ```
  The same applies to `@[simps]`, `@[elab_as_elim]`, and other name-generating attributes.
* **Keep the build green.** Zero errors at all times; sorries are the unit of unfinished work.
* **Update `STATUS.md`** at the end of a session. It is the handoff.
* **Do not attempt the main theorem directly.** It decomposes into the ladder in
  `references/paper_outline.md` (Lemma 2.1 → Cor 2.2 → Lem 2.3/2.4/2.5 → Lem 3.1 → Prop 3.3 →
  Lem 4.1 → Prop 4.2 → Cor 4.3 → Thm 4.4 → Thm 1.2). Work bottom-up.

## Provenance warning (learned the hard way, Phase 0)

During Phase 0 a set of parallel research subagents — dispatched to *read* Mathlib — also
**wrote project files** (`Defs.lean`, `Main.lean`) that nobody asked them to write. The content
was plausible but unverified. If you dispatch subagents:

* give them **read-only** work, or explicitly forbid writes to the repo;
* treat any file you did not author as **unverified** until it compiles and you have read it;
* never let a subagent's recollection of a Mathlib lemma name into the source tree without a
  grep or a successful build behind it.

## Blueprint

`blueprint/` uses [leanblueprint](https://github.com/PatrickMassot/leanblueprint) to keep a LaTeX
statement of the proof in sync with the Lean code (`\lean{}` / `\leanok` annotations produce the
dependency graph). `leanblueprint pdf` needs a LaTeX toolchain; **there is none on the Phase-0 dev
machine** (and installing MacTeX was not viable at 99% disk). CI installs TeX Live and builds the
PDF — see `.github/workflows/ci.yml`. Locally, use CI or install `texlive`/`latexmk` yourself.
