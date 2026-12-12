# Generalized star height at most two

[![Lean CI](https://github.com/Galuisss/generalized-star-height-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/generalized-star-height-lean/actions/workflows/lean.yml)

Lean 4.35 formalization of the main theorems of *Generalized star height at most two*.

```lean
import StarHeight.Main

example {α : Type*} [Finite α] (L : Language α) (hL : L.IsRegular) :
    OAI.GeneralizedStarHeight.HasHeightAtMost L 2 :=
  StarHeight.height_two L hL
```

The proof uses the [OpenAI expression semantics](OAI/README.md). The expression denotes the original language and takes complements over the original alphabet. The empty alphabet is included.

| Result | Entry point in `StarHeight` |
| --- | --- |
| [Theorem 1.1](StarHeight/Main.lean) | `height_two` |
| [Theorem 1.2](StarHeight/Main.lean) | `normalForm`, `sharedForm` |
| [Corollary 12.1](StarHeight/Main.lean) | `height_one_iff`, `universal_height_one_iff` |
| [Theorem 13.1](StarHeight/Powers.lean) | `Powers.heightOne` |
| [Theorem 14.1](StarHeight/Subsequences.lean) | `positionCounts`, `atMost_one_positionSubsequenceCount_fiber`, `atMost_one_subsequenceCount_fiber` |
| [Corollary 14.2](StarHeight/Subsequences.lean) | `periodic_nilpotent`, `recognized_nilpotent` |

## Proof structure

[NormalForm](StarHeight/NormalForm.lean) defines the Boolean and concatenation closure of finite languages and stars of finite unions of intersections of at most three sandwiches. The stronger `SharedForm` uses the same finite prefix code and inner star base throughout each union. Corollary 12.1 reduces the height-one conjecture to these generators.

[Assembly](StarHeight/Assembly.lean) proves Proposition 2.1 from two finite splittings. [Main](StarHeight/Main.lean) constructs them in `hasSplittings`. [ParamsFinish](StarHeight/ParamsFinish.lean) chooses both shift tables and all physical parameters. [ParamsCommit](StarHeight/ParamsCommit.lean) verifies every successful deep pair, [ParamsCover](StarHeight/ParamsCover.lean) selects a continuation, and [ParamsSeparation](StarHeight/ParamsSeparation.lean) excludes incompatible pairs. [Joint](StarHeight/Joint.lean) combines early and deep tests. [RunReads](StarHeight/RunReads.lean) and [Transmission](StarHeight/Transmission.lean) give the graph in Proposition 11.1 using one shared star.

## Verification

With Elan installed, run the following commands at the repository root.

```sh
lake exe cache get
./verify.sh
```

The script builds with warnings treated as errors and runs [Audit.lean](Audit.lean). It exports the safe declarations of both libraries and their transitive dependencies for replay by the Lean kernel and Nanoda. [Nanoda](nanoda.json) rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`.
