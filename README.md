# ErdosPrimitive

A Lean 4 formalization of J. D. Lichtman's
[*A proof of the Erdős primitive set conjecture*](https://arxiv.org/abs/2202.02384).

A set of integers greater than 1 is **primitive** if no distinct members divide one another.
Erdős proved in 1935 that

$$f(A) = \sum_{a \in A} \frac{1}{a \log a}$$

is uniformly bounded over primitive sets. He later conjectured that the primes attain the
largest value. This project follows Lichtman's proof of that conjecture.

## Statement

```lean
theorem erdos_primitive (A : Set ℕ) (hA : IsPrimitive A) : erdosSum A ≤ erdosConstant
```

The definitions are in [`ErdosPrimitive/Defs.lean`](ErdosPrimitive/Defs.lean):

```lean
def IsPrimitive (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 2 ≤ a) ∧ ∀ ⦃a b⦄, a ∈ A → b ∈ A → a ∣ b → a = b

noncomputable def erdosWeight (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) * Real.log n))
noncomputable def erdosSum (A : Set ℕ) : ℝ≥0∞ := ∑' a : A, erdosWeight (a : ℕ)
noncomputable def erdosConstant : ℝ≥0∞ := ∑' p : Nat.Primes, erdosWeight (p : ℕ)
```

The sums take values in `ℝ≥0∞`. A divergent sum is therefore `⊤`, whereas a nonsummable
real `tsum` is defined to be zero. Together with finiteness of `erdosConstant`, the main
inequality will imply convergence as well as the bound. The definition's docstring explains
the choice and the real-valued corollary.

## Progress

The main theorem is unfinished. There are **47 proved lemmas** in the first-party library
and **seven `sorry`s**, all in `Main.lean`.

Completed work includes the largest-prime-factor API, L-multiples and the trichotomy
(Lemma 2.1), Corollary 2.2, the least-prime-factor partition of the Erdős sum, the mass
rearrangement inequality (Lemma 4.1), and the `π/4` integral used in Proposition 4.2.
Mertens' theorems are vendored separately from PrimeNumberTheoremAnd.

The main obstacle is an effective prime-counting or Mertens estimate with constants strong
enough for the paper's argument. Experiment R2 found that the available bounds do not meet
either target considered. The finite cutoff can be much smaller than the paper's original
`10⁸` primes, but that reduction still needs a stronger analytic input.

| Document | Contents |
|---|---|
| [STATUS.md](STATUS.md) | Completed proofs, remaining work, and open decisions |
| [AUDIT.md](AUDIT.md) | Dependency audit against the pinned Mathlib source |
| [Paper outline](references/paper_outline.md) | Numbered results, dependencies, constants, and finite checks |
| [R2 report](experiments/R2/report.md) | Numerical feasibility analysis and corrections to R1 |
| [Project conventions](AGENTS.md) | Build instructions and contribution requirements |
| [Vendoring notes](ErdosPrimitive/Vendor/PNT/README.md) | Source revision, license, local changes, and axiom checks |

## Build

Lean and Mathlib are pinned to `v4.32.0`. Exact dependency revisions are committed in
`lake-manifest.json`. The Mathlib cache takes roughly 7 GB; check free disk space first.

```bash
lake exe cache get
lake build
./scripts/count_sorries.sh
./scripts/check_axioms.sh --allow-sorry
```

The build must have no errors. The seven unfinished statements produce expected warnings.
The axiom check allows `sorryAx` only when `--allow-sorry` is passed and rejects other
unexpected axioms. Run it without that flag when checking whether the proof is complete.

## Blueprint

The [`blueprint/`](blueprint/) directory contains the informal proof and its Lean references.
Both PDF and web builds need TeX; the web build also uses Graphviz.

```bash
python3 -m venv .venv
./.venv/bin/pip install -r blueprint/requirements.txt
PATH="$PWD/.venv/bin:$PATH" leanblueprint pdf
PATH="$PWD/.venv/bin:$PATH" leanblueprint web
```

CI installs the required tools and uploads the PDF and web output. Local build limitations
and earlier failures are recorded in [STATUS.md](STATUS.md).

## Proof requirements

- `sorry` is allowed only in `ErdosPrimitive/Main.lean`.
- The final theorem must depend on exactly `[propext, Classical.choice, Quot.sound]`;
  no other axioms are allowed.
- `native_decide` is not allowed because it introduces `Lean.ofReduceBool`.
- New dependencies and additional vendoring require maintainer approval.

## License

[Apache-2.0](LICENSE). Vendored code retains its upstream attribution and
[license](LICENSES/PrimeNumberTheoremAnd-LICENSE).
