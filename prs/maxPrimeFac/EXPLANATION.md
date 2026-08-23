# Everything in the `Nat.maxPrimeFac` PR, explained

This is the study document for the PR: every line, every design decision, and the process
around it, organized along the axes mathlib's PR review guide uses (style, documentation,
location, improvements, library integration). The goal is that you can defend every choice
in review **without** AI help — which is the bar mathlib's AI policy sets.

## 0. What the PR is, in one paragraph

It appends one definition and twelve lemmas to `Mathlib/Data/Nat/PrimeFin.lean` (the file
that owns the `Nat.primeFactors` API), defining `Nat.maxPrimeFac n`, the largest prime
factor of `n`, as `n.primeFactors.sup id`. Nothing else in the file changes — **zero import
changes**, no modifications to existing declarations. Mathlib has `Nat.minFac` (least prime
factor) with a rich API but no counterpart for the largest prime factor; this adds the dual.
Every declaration compiles with `import Mathlib.Data.Nat.PrimeFin` alone and `#print axioms`
reports exactly `[propext, Classical.choice, Quot.sound]` for each.

## 1. The target file and the scope you're writing inside

`PrimeFin.lean` is 135 lines on master. It starts with the module system header:

```
module
public import Mathlib.Data.Countable.Defs
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Set.Finite.Lattice
```

`module` opts the file into mathlib's module system; `public import` means the imported
module's public names are re-exported to users of this file. Then `@[expose] public section`
makes everything below it public API with definitions exposed (usable in downstream proofs
by unfolding). Then:

```
open Finset
namespace Nat
variable {a b k m n p : ℕ}
...
end Nat
```

Our block is inserted just before `end Nat`. Three consequences you must know:

- We never write `Nat.` prefixes — `namespace Nat` adds it. In the final library the def is
  `Nat.maxPrimeFac`, so `n.maxPrimeFac` works by dot notation.
- We never bind `{n p m : ℕ}` in lemma statements — the file-level `variable` line supplies
  them. Lean includes only the variables a declaration actually mentions.
- `open Finset` is in scope, but we still write `Finset.le_sup` etc. fully qualified in
  proof terms — both forms work; qualification is a readability choice.

**Location justification** (a review-guide axis): this file owns `primeFactors` and already
contains every neighbour our lemmas talk to (`mem_primeFactors`, `nonempty_primeFactors`,
`primeFactors_zero/_one/_eq_empty`, `le_of_mem_primeFactors`, `Prime.primeFactors`,
`primeFactors_mono`). `#find_home` would say the same. The result does not already exist:
`maxPrimeFac` / "largest prime factor" have zero hits on master; the only adjacent object is
the `Finset` with no distinguished maximum.

## 2. The definition

```lean
/-- The largest prime factor of `n`, or `0` when `n` has no prime factors, i.e. when `n ≤ 1`.
This is the largest-prime-factor counterpart of `Nat.minFac`, defined as the supremum of
`n.primeFactors`, so that the empty supremum yields `0`. -/
def maxPrimeFac (n : ℕ) : ℕ := n.primeFactors.sup id
```

- `n.primeFactors : Finset ℕ` is the finite set of prime divisors of `n`. It is **empty**
  for `n = 0` and `n = 1` (`0` is by convention: everything divides 0, but the definition
  goes through `primeFactorsList`, which is `[]` at 0).
- `Finset.sup s f` folds the lattice join `⊔` over `f` of the elements, starting from the
  bottom element `⊥`. It needs `SemilatticeSup α` and `OrderBot α`; for `ℕ`, `⊔ = max` and
  `⊥ = 0`. With `f = id`, `s.sup id` is "the maximum element of `s`, or `0` if `s = ∅`".
- So `maxPrimeFac 12 = max 2 3 = 3`, `maxPrimeFac p = p` for prime `p`,
  `maxPrimeFac 0 = maxPrimeFac 1 = 0`.

**Why this shape and not the alternatives** (be ready for this question):

| alternative | why not |
|---|---|
| `if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0` | works (it was our first draft) but is `noncomputable` as written, threads a nonemptiness witness through every proof, and gets no lemmas for free |
| `n.primeFactors.max` | returns `WithBot ℕ` (essentially `Option ℕ`), so every use site pays an unwrapping cost |
| via `primeFactorsList.getLast` | list-based, needs sortedness reasoning, ugly |
| `n.factorization.support.sup id` | same value, but `factorization` lives much higher in the import hierarchy |

`sup id` wins because it is **total** (no proof argument), **computable** (it's a fold —
the first draft was `noncomputable`, this one is not, and reviewers prefer computable
definitions when natural), and **inherits an API**: `sup_empty`, `sup_singleton`, `le_sup`,
`sup_le`, `sup_mono`, `exists_mem_eq_sup` make almost every lemma below a one-liner.

**The junk value 0 — the biggest design decision.** `minFac` chose junk values
`minFac 0 = 2`, `minFac 1 = 1`; we choose `0` for both, because that is what the empty
supremum structurally gives (`⊥ = 0`). Consequences you must own:

- `maxPrimeFac_le : maxPrimeFac n ≤ n` becomes **unconditional** (compare `minFac_le`,
  which needs `0 < n` because `minFac 0 = 2 > 0`). This is a strict improvement.
- `maxPrimeFac_dvd` must be **guarded by `n ≠ 1`**, because `maxPrimeFac 1 = 0` and
  `0 ∤ 1`. (At `n = 0` it still holds: `0 ∣ 0`.) With junk value `1` it would be
  unconditional, mirroring `minFac_dvd` — but then `maxPrimeFac_le` needs a guard and the
  clean `sup` phrasing is lost. This trade is flagged as an explicit reviewer question in
  the PR body; either answer is defensible, and if the reviewer prefers `1`, the switch is
  mechanical.
- `maxPrimeFac n = 0` becomes a clean detector for "no prime factors"
  (`maxPrimeFac_eq_zero`).

**Docstring**: mandatory — mathlib's `docBlame` linter fails CI on any `def` without one.
It states the junk-value convention (the one thing a user must know) and cross-references
`Nat.minFac` (the review guide asks for cross references).

## 3. The twelve lemmas, one at a time

House style notes that apply throughout: this file uses `lemma` (not `theorem`); `@[simp]`
is written inline on the same line; proofs ≤ 100 characters per line; property lemmas of a
simple def carry no docstrings (matching the `primeFactors` neighbours — only two lemmas
with genuine mathematical content get one).

### 3.1 `maxPrimeFac_zero`, `maxPrimeFac_one`

```lean
@[simp] lemma maxPrimeFac_zero : maxPrimeFac 0 = 0 := by
  simp only [maxPrimeFac, primeFactors_zero, Finset.sup_empty, Nat.bot_eq_zero]
```

Value-at-a-literal lemmas, named `f_zero` / `f_one` with the `eq` omitted per the naming
conventions (mirror: `minFac_zero`, `minFac_one`). Proof: `simp only [h₁, …]` rewrites with
exactly the given lemmas (no global simp set): unfold `maxPrimeFac` (a def name in a simp
set means "use its defining equation"), rewrite `primeFactors 0 = ∅`
(`primeFactors_zero`, already in the file), then `∅.sup f = ⊥` (`Finset.sup_empty`), then
`⊥ = 0` on ℕ (`Nat.bot_eq_zero`, from `Mathlib/Order/Nat.lean`, already in the closure).

Why not `rfl`? `primeFactors` is built on `primeFactorsList`, which is defined by
well-founded recursion — such definitions don't reduce definitionally, so `rfl` stalls.
This is a standard Lean 4 gotcha worth being able to articulate.

`@[simp]` because a value at a literal is canonical simp material. Note the file precedent:
`primeFactors_zero`, `primeFactors_one`, **and** `primeFactors_eq_empty` are all `@[simp]`
there simultaneously, which is also the precedent for our choice below to leave
`maxPrimeFac_eq_zero` un-tagged or tag it — we left it off; if a reviewer asks to tag it,
that matches the file's own pattern and is fine.

### 3.2 `maxPrimeFac_mem`

```lean
lemma maxPrimeFac_mem (hn : 1 < n) : maxPrimeFac n ∈ n.primeFactors := by
  obtain ⟨p, hp, he⟩ := n.primeFactors.exists_mem_eq_sup (nonempty_primeFactors.mpr hn) id
  simpa only [maxPrimeFac, he, id_eq] using hp
```

The mathematical content: **the sup is attained**. This is *not* automatic — in a general
lattice `s.sup f` need not be of the form `f x` for `x ∈ s` (think of two incomparable
elements whose join is a third thing). It holds here because ℕ is a `LinearOrder`, and
`Finset.exists_mem_eq_sup : s.Nonempty → ∀ f, ∃ i ∈ s, s.sup f = f i` packages exactly
that. `nonempty_primeFactors : n.primeFactors.Nonempty ↔ 1 < n` (in the file) converts the
hypothesis; this is also why `1 < n` — and not `n ≠ 0` — is the right guard for the whole
membership family: `primeFactors` is empty for `n ≤ 1`.

Tactics: `obtain ⟨p, hp, he⟩ := …` destructures the existential into a witness `p`,
`hp : p ∈ n.primeFactors`, `he : n.primeFactors.sup id = id p`. `simpa only [...] using hp`
means "simp the goal with these lemmas, then close it with `hp`": unfolding `maxPrimeFac`
and rewriting with `he` turns the goal into `id p ∈ n.primeFactors`, and `id_eq : id a = a`
cleans off the `id`.

This lemma originally went through `Finset.max'` (which forced an extra import); rewriting
it via `exists_mem_eq_sup` is what made the PR import-free.

### 3.3 `le_maxPrimeFac` — the lower-bound workhorse

```lean
lemma le_maxPrimeFac (h : p ∈ n.primeFactors) : p ≤ maxPrimeFac n := by
  simpa only [maxPrimeFac, id_eq] using Finset.le_sup (f := id) h
```

"Every prime factor is at most the largest one." From `Finset.le_sup : b ∈ s → f b ≤ s.sup f`
with the named argument `(f := id)`; `simpa` cleans `id p` to `p`.

**Statement-shape decision** (asked in the PR body): a first draft had a second lemma
`le_maxPrimeFac_of_prime_dvd (hp : p.Prime) (hdvd : p ∣ n) (hn : n ≠ 0)`. It was cut, for
three reasons you should be able to recite. (1) *Naming*: the conventions require one `of`
per hypothesis (`C_of_A_of_B`), so that name was malformed; the correct
`le_maxPrimeFac_of_prime_of_dvd` is clumsy. (2) *Redundancy*: `p.Prime ∧ p ∣ n ∧ n ≠ 0` is
exactly `p ∈ n.primeFactors` (`mem_primeFactors`), so the membership form subsumes it; a
caller writes `le_maxPrimeFac (mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)`. (3) *Precedent*:
`Finset.le_max'` has the same single-membership-hypothesis shape.

The name reads the conclusion left to right: `p ≤ maxPrimeFac n` → `le_maxPrimeFac`, with
the membership hypothesis left implicit — same convention that names `Finset.le_max'`.

### 3.4 `maxPrimeFac_le` — unconditional upper bound

```lean
lemma maxPrimeFac_le (n : ℕ) : maxPrimeFac n ≤ n := by
  simp only [maxPrimeFac]
  exact Finset.sup_le fun _ hp => le_of_mem_primeFactors hp
```

Dual direction: the sup is the **least** upper bound, so to bound it above it suffices to
bound every element: `Finset.sup_le : (∀ b ∈ s, f b ≤ a) → s.sup f ≤ a`. Each prime factor
is `≤ n` by `le_of_mem_primeFactors` (in the file). For `n ≤ 1` the sup is `0 ≤ n` — which
is why **no hypothesis is needed**, and why the binder is the explicit `(n : ℕ)` (a lemma
with no hypotheses about `n` takes it explicitly; also, leaving a vacuous `0 < n` guard
would trip the `unusedArguments` linter). Contrast `minFac_le`, which requires `0 < n` —
this unconditionality is a concrete selling point of junk value `0`.

The `fun _ hp => …` term is an anonymous function proving `∀ b ∈ s, id b ≤ n`; `id b ≤ n`
and `b ≤ n` are definitionally equal, so `exact` accepts it without a rewrite.

### 3.5 `maxPrimeFac_eq_zero`

```lean
lemma maxPrimeFac_eq_zero : maxPrimeFac n = 0 ↔ n = 0 ∨ n = 1 := by
  rw [← primeFactors_eq_empty]
  constructor
  · intro h
    by_contra hne
    replace hne := Finset.nonempty_iff_ne_empty.mpr hne
    exact (prime_of_mem_primeFactors (maxPrimeFac_mem (nonempty_primeFactors.mp hne))).pos.ne' h
  · intro h
    simp only [maxPrimeFac, h, Finset.sup_empty, Nat.bot_eq_zero]
```

Characterizes the junk range: the value is `0` **exactly** when there are no prime factors.
Mirrors the file's `primeFactors_eq_empty : n.primeFactors = ∅ ↔ n = 0 ∨ n = 1`, and the
first move `rw [← primeFactors_eq_empty]` literally swaps the right-hand side for
`n.primeFactors = ∅` using that iff backwards, so the rest of the proof talks about
emptiness.

Forward direction, by contradiction: suppose `maxPrimeFac n = 0` but the finset is *not*
empty. `by_contra hne` gives `hne : ¬(n.primeFactors = ∅)`;
`Finset.nonempty_iff_ne_empty.mpr` upgrades that to `Nonempty`. Then the max is a member
(`maxPrimeFac_mem`), members are prime (`prime_of_mem_primeFactors`), primes are positive
(`.pos`), and `.ne'` turns `0 < x` into `x ≠ 0` — contradicting `h`. (Subtle point: an
earlier draft did `rw [← Finset.nonempty_iff_ne_empty] at hne` and it failed, because `rw`
matches syntax trees and the hypothesis was in raw `¬(… = ∅)` form while the lemma is
stated with `≠` — the two are definitionally but not syntactically equal. Applying the iff
as a *function* (`.mpr`) works up to definitional equality. Good example of `rw`-vs-term
mechanics.)

Backward: if the finset is empty, the sup is `⊥ = 0` — same rewrite chain as 3.1, with `h`
(the emptiness equation) in the simp set.

Not `@[simp]`: it would overlap with `maxPrimeFac_zero/_one` on literals (`simpNF`
territory). The file's own precedent tags all three of its analogues, so tagging is
defensible too — a reviewer may go either way.

### 3.6 `maxPrimeFac_dvd`

```lean
lemma maxPrimeFac_dvd (hn : n ≠ 1) : maxPrimeFac n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact dvd_of_mem_primeFactors (maxPrimeFac_mem (by omega))
```

The hypothesis is **exactly minimal**, and you should be able to prove it at the boundary:
at `n = 0`, `maxPrimeFac 0 = 0` and `0 ∣ 0` holds (`Dvd` on ℕ: `a ∣ 0` always); at
`n = 1`, `maxPrimeFac 1 = 0` and `0 ∣ 1` is false. So `n ≠ 1` (weaker than the `1 < n` a
naive port would use) is the truth set.

Proof: `rcases eq_or_ne n 0 with rfl | hn0` splits on `n = 0 ∨ n ≠ 0`; the `rfl` pattern
substitutes `n := 0` in the goal, which plain `simp` closes (`maxPrimeFac_zero` is `@[simp]`,
then `0 ∣ 0` is simp-trivial). Otherwise `n ≠ 0` and `n ≠ 1` give `1 < n` by `omega`
(the decision procedure for linear arithmetic over ℕ/ℤ), and membership gives divisibility
via the file's `dvd_of_mem_primeFactors`.

### 3.7 `maxPrimeFac_prime`, `two_le_maxPrimeFac`

```lean
lemma maxPrimeFac_prime (hn : 1 < n) : (maxPrimeFac n).Prime :=
  prime_of_mem_primeFactors (maxPrimeFac_mem hn)

lemma two_le_maxPrimeFac (hn : 1 < n) : 2 ≤ maxPrimeFac n :=
  (maxPrimeFac_prime hn).two_le
```

Term-mode one-liners (no `by`): when a proof is a single function application, mathlib style
prefers the bare term. Members of `primeFactors` are prime; primes are `≥ 2`
(`Nat.Prime.two_le`, used via dot notation on the proof of primality). `two_le_maxPrimeFac`
subsumes positivity (`0 < maxPrimeFac n`), which is why there is no separate
`maxPrimeFac_pos`; if a reviewer wants one for `positivity`-extension convenience it is a
one-line addition. Naming: the conclusion `2 ≤ maxPrimeFac n` read left to right; mirror
`minFac_prime` for the suffix-`prime` form (predicates are normally name *prefixes*, but
`Prime` is one of the established atom-like exceptions, and the direct analogue in the
`minFac` API suffixes it).

### 3.8 `Prime.maxPrimeFac_eq`

```lean
@[simp] lemma Prime.maxPrimeFac_eq (hp : p.Prime) : maxPrimeFac p = p := by
  simp only [maxPrimeFac, hp.primeFactors, Finset.sup_singleton, id_eq]
```

Primes are fixed points. Proof: `hp.primeFactors` is the file's
`Nat.Prime.primeFactors : p.primeFactors = {p}` (dot notation on the hypothesis!); then
`Finset.sup_singleton : {b}.sup f = f b` and `id_eq` finish.

Namespace choice: the declaration lives at `Nat.Prime.maxPrimeFac_eq`, so any
`hp : p.Prime` gives `hp.maxPrimeFac_eq` — the dot-notation idiom the naming guide
recommends for hypothesis-projection lemmas. Direct mirror: `Nat.Prime.minFac_eq :
minFac p = p` (verified to exist at `Data/Nat/Prime/Defs.lean:333`). `@[simp]` as a
*conditional* simp lemma: simp will rewrite `maxPrimeFac p ↦ p` whenever it can discharge
`p.Prime` from the context.

### 3.9 `minFac_le_maxPrimeFac`

```lean
lemma minFac_le_maxPrimeFac (hn : 1 < n) : minFac n ≤ maxPrimeFac n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  exact le_maxPrimeFac ((minFac_prime hn1).mem_primeFactors (minFac_dvd n) hn0)
```

The bridge between the two extremal-factor functions. `minFac n` is prime (needs `n ≠ 1`)
and divides `n`, hence is a member (`Nat.Prime.mem_primeFactors`, in the file, applied by
dot notation and needing `n ≠ 0`), hence `≤` the max by 3.3. The `1 < n` hypothesis is
**necessary at both ends**, which is worth being able to say: at `n = 1`,
`minFac 1 = 1 > 0 = maxPrimeFac 1`; at `n = 0`, `minFac 0 = 2 > 0 = maxPrimeFac 0`. The
junk values genuinely collide here, so no weaker guard works. `have … := by omega`
introduces the two disequalities from `1 < n`.

### 3.10 `maxPrimeFac_le_maxPrimeFac_of_dvd`

```lean
/-- `maxPrimeFac` is monotone under divisibility: `m ∣ n` and `n ≠ 0` give
`maxPrimeFac m ≤ maxPrimeFac n`. -/
lemma maxPrimeFac_le_maxPrimeFac_of_dvd (hmn : m ∣ n) (hn : n ≠ 0) :
    maxPrimeFac m ≤ maxPrimeFac n := by
  simp only [maxPrimeFac]
  exact Finset.sup_mono (primeFactors_mono hmn hn)
```

Monotonicity under divisibility, and the payoff of the `sup` design in its purest form:
`primeFactors_mono : m ∣ n → n ≠ 0 → primeFactors m ⊆ primeFactors n` (in the file) plus
`Finset.sup_mono : s₁ ⊆ s₂ → s₁.sup f ≤ s₂.sup f`. Done. The `n ≠ 0` is necessary:
everything divides `0`, but `maxPrimeFac 0 = 0`, so e.g. `m = 2 ∣ 0 = n` would claim
`2 ≤ 0`. Naming: both sides of the conclusion are `maxPrimeFac` applications, so both
appear (`maxPrimeFac_le_maxPrimeFac`), then the hypothesis with `of` (`_of_dvd`; the `n ≠ 0`
side condition is conventionally not named). This lemma gets a docstring because
"monotone under divisibility" is genuine mathematical content, not a formal shuffle. Also
the two-line `1 < n`-vs-`1 ≥ n` case split of the first draft is gone — a review-guide
"better proof structure" improvement we made to ourselves.

## 4. `@[simp]` decisions in one place

Tagged: `maxPrimeFac_zero`, `maxPrimeFac_one` (values at literals),
`Prime.maxPrimeFac_eq` (conditional rewrite to a strictly simpler term). Untagged and why:
`maxPrimeFac_eq_zero` (overlaps the literal lemmas; file precedent would also allow
tagging), `maxPrimeFac_mem`/`_prime` (conditional *facts*, not rewrites — simp lemmas
should be equations/iffs that simplify), the `≤` lemmas (inequalities are not simp normal
forms). None of the tagged lemmas can loop: each rewrites a `maxPrimeFac` application to
something not containing `maxPrimeFac`.

## 5. What is deliberately NOT in the PR

Small, self-contained first PRs are explicitly requested by the contribution guide, so we
cut everything not needed to establish the definition: the multiplicative law
(`maxPrimeFac (m * n) = max (maxPrimeFac m) (maxPrimeFac n)` for `m, n ≠ 0`), coprimality
variants, the `IsPrimePow`/prime-power characterization of `minFac = maxPrimeFac`, links to
`Nat.factorization.support`, and a `maxPrimeFac_pos` corollary. Each is a clean follow-up
under this definition. The PR body says so, which also signals to the reviewer that the
omissions are deliberate.

## 6. Verification status — what is proven vs. what CI must still confirm

Locally verified (on Mathlib v4.32.0, whose `primeFactors`/`Finset.sup` API is identical to
master for everything used — every name was additionally grepped in master's actual files):

- the exact block compiles with `import Mathlib.Data.Nat.PrimeFin` **alone**;
- `#print axioms` on all 13 declarations: exactly `[propext, Classical.choice, Quot.sound]`
  (no `sorryAx`, no `Lean.ofReduceBool`);
- every added line is ≤ 100 characters; the file keeps a single trailing newline.

Residual risks (small, and CI catches all of them): master is a moving target, so a rename
between our check and the PR could break a name; we did not run mathlib's full `runLinter`
locally (docBlame, simpNF, unusedArguments — the block was written against their rules but
CI is the arbiter); and a linter may have an opinion about the un-tagged `eq_zero`. If CI
fails, the fix loop is: edit, commit, push — never rebase once review has started (mathlib
squashes on merge anyway).

## 7. The process, start to finish

1. **Zulip first (recommended, not optional in spirit).** Mathlib's AI policy says review
   teams may summarily close LLM-assisted PRs from authors who haven't engaged with the
   community about them. Post in the `#mathlib4` channel before opening — in your own words
   (the policy explicitly forbids LLM-written Zulip/GitHub prose). Suggested content, to
   rewrite yourself: you're formalizing Lichtman's Erdős primitive set proof, need the
   largest prime factor, noticed mathlib has `minFac` but no dual; propose
   `Nat.maxPrimeFac := n.primeFactors.sup id` in `Data/Nat/PrimeFin.lean`, junk value 0;
   ask about the two open choices (junk 0 vs 1, `maxPrimeFac` vs `maxPrimeFactor`).
   Getting a maintainer's "sounds good" *before* the PR exists converts the review from
   "is this welcome?" to "is this correct?".
2. **Open the PR** — exact commands in `PR.md` (fork exists; branch `Nat_maxPrimeFac`; copy
   `PrimeFin_FULL.lean` over `Mathlib/Data/Nat/PrimeFin.lean`; commit; push;
   `gh pr create` with `PR_body.md`). Title `feat(Data/Nat/PrimeFin): add Nat.maxPrimeFac`
   follows the commit conventions (type `feat`, scope = file path, imperative description).
   No `lake exe mk_all` (no new file); no local build required (CI compiles; a local
   `lake build Mathlib.Data.Nat.PrimeFin` after `lake exe cache get` is optional and needs
   ~15 GB free, which the current machine lacks).
3. **Immediately after opening**: comment `LLM-generated` on the PR (adds the required
   label; the disclosure paragraph is already in the description). The `t-number-theory`
   topic label is usually auto-applied; add it by comment if not.
4. **Do not add the `easy` label**: the guide disqualifies PRs that add definitions or new
   simp lemmas, which this does.
5. **Lifecycle**: green CI puts the PR on the review queue. A reviewer comments and may add
   `awaiting-author`; you address each comment with a new commit, click "resolve
   conversation" per item, then remove the label (comment `-awaiting-author`) to re-enter
   the queue. A reviewer who is satisfied adds `maintainer-merge`; a maintainer approves
   with `bors merge` / `bors r+`; the bors bot batches, rebuilds, and squash-merges. If a
   maintainer *delegates*, you get final say: make the last tweaks and comment
   `bors merge` yourself (delegations expire after two weeks). A `merge-conflict` label
   means master moved under you — resolve via GitHub's editor and the label clears.
6. **Zulip `#new members`**: introduce yourself and link the PR (the how-to guide asks for
   this). If review stalls for weeks, a polite topic in `#PR reviews` is the sanctioned
   nudge.

## 8. The AI-policy reality check

The PR body discloses Claude use (required) and commits you to the `LLM-generated` label
(required). The policy's substantive demand is that *you* understand every design decision
and can justify it unaided — that is what this document is for. The honest posture in
review: the definition shape, junk value, hypothesis minimality, and naming are decisions
you can now argue from first principles; the compile/axiom verification is machine-checked
fact. If a reviewer proposes changes (junk value 1, a rename, tagging `eq_zero`), none of
them threaten the substance — implement, push, continue. What you should *not* do is respond
to review comments with LLM-drafted prose; the policy forbids it and reviewers notice.
