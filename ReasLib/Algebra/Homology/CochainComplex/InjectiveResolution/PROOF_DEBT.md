# Proof Debt: Homotopy Comparison of Injective Resolutions

`Comparison.lean` introduces no chosen comparison morphism. The common-source
comparison equation is the explicit predicate `IsHomotopyComparison`; every
deferred fact is proposition-valued.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `CochainComplex/InjectiveResolution/Comparison` | `comparison_bijective` | Precomposition with an injective-resolution quasi-isomorphism is bijective in the homotopy category. |
| `CochainComplex/InjectiveResolution/Comparison` | `isIso_of_isHomotopyComparison` | A compatible comparison of injective resolutions is invertible. |
| `CochainComplex/InjectiveResolution/Comparison` | `existsUnique_homotopyComparison` | Existence and uniqueness of the compatible homotopy comparison. |
| `CochainComplex/InjectiveResolution` | `InjectiveResolution.eventually_isZero_homology` | Transport the lower bound on the resolving complex across its quasi-isomorphism. |

This avoids exposing a noncomputable comparison map whose data would depend on
an unresolved uniqueness proof.
