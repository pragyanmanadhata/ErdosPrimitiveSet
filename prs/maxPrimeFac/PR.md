# Mathlib PR — `Nat.maxPrimeFac` (largest prime factor)

**Status:** authored, hardened to Mathlib conventions, and compile-verified axiom-clean
(`[propext, Classical.choice, Quot.sound]`) against the exact import set. Ready to submit.

## Files here
- **`PrimeFin_FULL.lean`** — master's `Mathlib/Data/Nat/PrimeFin.lean` with both edits already applied
  (the sorted `public import Mathlib.Data.Finset.Max` + the `Nat.maxPrimeFac` block). Drop-in replacement.
- **`PrimeFin_block.lean`** — just the two edits (import + declarations), if you prefer to paste.
- **`PR_body.md`** — the PR description (Mathlib-idiomatic; lists API + design questions for the reviewer).
- **`verify.lean`** — standalone re-proof with `#print axioms` gates (imports = PrimeFin + Finset.Max).

## Title
`feat(Data/Nat/PrimeFin): add Nat.maxPrimeFac`

## Submit (fork already exists at github.com/pragyanmanadhata/mathlib4)
```bash
gh repo clone pragyanmanadhata/mathlib4 && cd mathlib4
git switch -c Nat_maxPrimeFac
cp /Users/sgarg/ErdosPrimitive/prs/maxPrimeFac/PrimeFin_FULL.lean Mathlib/Data/Nat/PrimeFin.lean
git commit -am "feat(Data/Nat/PrimeFin): add Nat.maxPrimeFac"
git push -u origin Nat_maxPrimeFac
gh pr create -R leanprover-community/mathlib4 --base master --head pragyanmanadhata:Nat_maxPrimeFac \
  --title "feat(Data/Nat/PrimeFin): add Nat.maxPrimeFac" \
  --body-file /Users/sgarg/ErdosPrimitive/prs/maxPrimeFac/PR_body.md
```
No local `lake` build needed — CI compiles it. Then introduce yourself + link the PR on Zulip
`#new members` so a reviewer picks it up; a maintainer merges via `bors`.
