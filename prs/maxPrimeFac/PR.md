# Mathlib PR — `Nat.maxPrimeFac` (largest prime factor)

The proposal adds `Nat.maxPrimeFac` and its basic properties. The block was compiled
against its exact import set on the pinned Mathlib, with no unexpected axioms.
Submission to the current upstream branch still needs review and CI.

## Files

- `PrimeFin_FULL.lean`: the upstream snapshot with the declaration block inserted.
  Existing declarations and imports are unchanged.
- `PrimeFin_block.lean`: only the declarations to insert before `end Nat`.
- `PR_body.md`: draft description, API list, design questions, and disclosure.
- `verify.lean`: standalone verification using `Mathlib.Data.Nat.PrimeFin` and axiom checks.
- `EXPLANATION.md`: definition and proof notes.

## Title

`feat(Data/Nat/PrimeFin): add Nat.maxPrimeFac`

## Submission commands

The recorded fork is `pragyanmanadhata/mathlib4`. Check the current upstream file before
copying the prepared snapshot so that later upstream changes are not overwritten.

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
The recorded workflow relies on upstream CI for the final build and lint checks.
The submission notes require the `LLM-generated` label; the disclosure is already in
`PR_body.md`. Discuss the proposal on Zulip `#mathlib4` before submission and introduce
yourself in `#new members` as requested by the contribution guide. Check the current
upstream policy before posting. A maintainer handles the merge through `bors`.
