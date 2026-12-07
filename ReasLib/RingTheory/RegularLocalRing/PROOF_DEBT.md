# Proof Debt: Regular Local Rings

The projective-dimension consequences are proposition-valued and do not select a resolution,
basis, filtration, or universe lift as public data.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| RegularLocalRing/AssociatedGraded | IsLocalRing.IsRegularSystemOfParameters.associatedGradedMap_injective | Prove injectivity of the canonical polynomial evaluation map attached to a regular system of parameters; surjectivity is supplied by the generic presentation API. |
| RegularLocalRing/AssociatedGraded | IsRegularLocalRing.associatedGradedEquivMvPolynomial | Choose a regular system of parameters of the prescribed dimension and package its canonical equivalence as a nonempty result. |
| RegularLocalRing/ProjectiveDimension | IsRegularLocalRing.finiteFreeResolutionLengthLE_of_moduleDepth | Prove the Auslander--Buchsbaum depth formula through a finite free resolution, with universe transport internal to the proof. |
| RegularLocalRing/ProjectiveDimension | IsRegularLocalRing.hasProjectiveDimensionLE_of_moduleDepth | Forget finite-freeness and apply the bounded free-resolution projective-dimension bridge. |
| RegularLocalRing/GlobalDimension | IsRegularLocalRing.hasGlobalDimensionLE_of_ringKrullDim | Bound finite modules by the depth formula, then apply the ideal-quotient global-dimension criterion. |
| RegularLocalRing/Completion | isRegularLocalRing_iff_isRegularLocalRing_maximalIdeal_adicCompletion | Prove ascent by the regular closed fiber of the faithfully flat local completion map, and descent by flat local regularity. |
