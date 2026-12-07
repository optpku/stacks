# Proof Debt: Kummer Finite Levels After Base Change

This manifest covers branch and global tensor-base-change owners for tags `09F4` and `09F5`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `KummerArtinSchreier.FiniteLevel.IsExtension.OnBranch.spec` | Unfold the branch finite-level existential. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.OnBranch.of_spec` | Package the supplied normalization support in the branch existential. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBranch.spec` | Unfold the exact-level branch existential. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBranch.of_spec` | Package the supplied normalization support in the exact-level branch existential. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.OnBranch.exists_level` | Apply inner finite-level existence under the stored normalization pins and retain the same support. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBranch.toExtension` | Forget the inner exact level and retain the same branch normalization. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBranch.unique` | Align proof-valued normalization pins on the fixed branch and apply inner level uniqueness. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.OnBaseChange.spec` | Unfold the global finite-level base-change existential. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.OnBaseChange.of_spec` | Package the supplied global normalization support. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.OnBaseChange.toAfterBaseChange` | Choose the unique reduced branch of the field base change and transport normalization and finite-level witnesses across the quotient/tensor equivalences. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBaseChange.spec` | Unfold the global exact-level base-change existential. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBaseChange.of_spec` | Package the supplied exact-level global normalization support. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.AfterBaseChange.toExtension` | Keep the same branch and forget its exact level. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBaseChange.toExtension` | Forget the inner exact level and retain the same global normalization. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBaseChange.toAfterBaseChange` | Transport the exact-level support to the unique reduced field branch. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBaseChange.unique` | Align proof-valued global normalization pins and apply inner level uniqueness. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.OnBaseChange.exists_level` | Apply inner finite-level existence and retain the same global normalization support. | `:= sorry` existence proposition |

## Instance audit

The local field, algebra, DVR, and fraction-ring declarations in `Normalization.IsExtension` and
`Normalization.IsAtLevel` are deliberate proof-local or definitional-equality pins.  Tensor products
carry competing left/right algebra structures, so exporting any of these as global instances would
create unstable diamonds.  Transport theorems must align proof-valued pins by proof irrelevance
rather than reconstruct ambient instances at call sites.

## Data audit

`Normalization` is a proposition-valued support structure; its carriers and both algebra actions are
explicit parameters.  `branchBaseAlgebra` and `tensorBaseAlgebra` are explicit composites of named
ring homomorphisms.  `BranchNormalization` and `BaseChangeNormalization` are transparent
proposition views, and every `OnBranch`, `OnBaseChange`, or `AfterBaseChange` owner is a genuine
existence proposition.  This leaf makes no public field, branch, maximal ideal, or normalization
choice by `sorry`; the bottom-of-file `#print axioms` commands audit the concrete algebra views.

