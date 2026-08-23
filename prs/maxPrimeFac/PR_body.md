Add `Nat.maxPrimeFac n`, the largest prime factor of `n`, defined as `n.primeFactors.sup id` (so it returns `0` when `n` has no prime factors, i.e. when `n ≤ 1`). This is the largest-prime-factor counterpart of `Nat.minFac` (the smallest prime factor); Mathlib previously had no total function for the largest prime factor.

Defining it as `Finset.sup id` keeps it computable and lets the property lemmas reuse the existing `Finset.sup` API (`sup_empty`, `sup_singleton`, `le_sup`, `sup_le`), rather than reasoning through `WithBot` or an ad-hoc `dite`.

## Main definitions

* `Nat.maxPrimeFac n` — the largest prime factor of `n`, or `0` if `n ≤ 1`.

## Main statements

* `Nat.maxPrimeFac_zero`, `Nat.maxPrimeFac_one` — boundary values (both `0`).
* `Nat.maxPrimeFac_mem` — `1 < n → maxPrimeFac n ∈ n.primeFactors`.
* `Nat.le_maxPrimeFac` — `p ∈ n.primeFactors → p ≤ maxPrimeFac n` (the lower-bound workhorse, mirroring `Finset.le_max'`).
* `Nat.maxPrimeFac_le` — `maxPrimeFac n ≤ n` (unconditional).
* `Nat.maxPrimeFac_eq_zero` — `maxPrimeFac n = 0 ↔ n = 0 ∨ n = 1`.
* `Nat.maxPrimeFac_dvd` — `n ≠ 1 → maxPrimeFac n ∣ n`.
* `Nat.maxPrimeFac_prime`, `Nat.two_le_maxPrimeFac` — `1 < n → (maxPrimeFac n).Prime` / `2 ≤ maxPrimeFac n`.
* `Nat.Prime.maxPrimeFac_eq` — `p.Prime → maxPrimeFac p = p` (mirrors `Nat.Prime.minFac_eq`).
* `Nat.minFac_le_maxPrimeFac` — `1 < n → minFac n ≤ maxPrimeFac n`.
* `Nat.maxPrimeFac_le_maxPrimeFac_of_dvd` — `m ∣ n → n ≠ 0 → maxPrimeFac m ≤ maxPrimeFac n` (monotone under divisibility).

## Design choices for the reviewer

* **Junk value `0` vs `1`.** For `n ≤ 1` (`n.primeFactors = ∅`) the value is `0`, obtained structurally as the empty supremum `⊥`. This differs from `minFac 1 = 1`. Consequence: `maxPrimeFac_le` is unconditional, but `maxPrimeFac_dvd` must be guarded by `n ≠ 1` (it is false at `n = 1`: `0 ∤ 1`). The alternative junk value `1` would make `maxPrimeFac_dvd` unconditional (mirroring `minFac_dvd`) but breaks the unconditional `maxPrimeFac_le` and abandons the `sup id` phrasing. I chose `0`; happy to switch if the reviewer prefers `minFac` parity on `dvd`.
* **Name `maxPrimeFac` vs `maxPrimeFactor`.** `maxPrimeFac` mirrors the `Nat.minFac` atom; `maxPrimeFactor` would match the fuller `primeFactors` spelling. (`maxFac` is avoided as the largest factor of `n` is `n` itself.)
* **`le_maxPrimeFac` shape.** Stated with a single membership hypothesis (mirroring `Finset.le_max'`) rather than a two-hypothesis `prime`/`dvd` form, which would be malformed by the naming convention and false at `n = 0`. Could alternatively be spelled `le_maxPrimeFac_of_mem`, with a `Nat.Prime.le_maxPrimeFac` dot-notation convenience added.

Only the `def` carries a docstring, matching the file's house style (`lemma` keyword, inline `@[simp]`); the property lemmas are left bare like their `primeFactors`/`minFac` neighbours. **No import changes**: everything used (the `Finset.sup` API including `exists_mem_eq_sup`, and `Nat.bot_eq_zero`) is already in the file's import closure, and `open Finset` is already in scope. The multiplicative law (`maxPrimeFac (a * b) = max (maxPrimeFac a) (maxPrimeFac b)`) and `IsPrimePow` / coprimality restatements are deferred to a follow-up.

This PR is axiom-clean (`#print axioms` on the new declarations reports only `propext`/`Classical.choice`/`Quot.sound`; no `sorryAx`).

## AI usage

This PR was prepared with substantial assistance from Claude (Anthropic), used through Claude Code: the definition and lemma set were drafted and iterated with the model against the naming/style/documentation guides, and every declaration was compile-checked locally against the file's exact import set (`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound` for each; no `sorryAx`). I have reviewed every line and the design decisions below reflect choices I understand and can defend. I will add the `LLM-generated` label.
