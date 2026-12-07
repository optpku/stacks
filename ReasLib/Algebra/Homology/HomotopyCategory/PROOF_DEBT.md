# Proof Debt: Homotopy-Category APIs

The bounded homotopy functors, comparison isomorphisms, and normalized
degreewise-split model structure are explicit data. Remaining `sorryAx`
dependencies are confined to proposition-valued membership, computation,
additivity, triangulatedness, and existence claims.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `HomotopyCategory/Bounded` | boundedness preservation, additivity, and `IsTriangulated` for `Functor.mapHomotopyCategoryMinus` and `Functor.mapHomotopyCategoryBounded` | Transport support bounds through the ambient homotopy functor and apply the generic exact-lift criterion. The `CommShift` structures are built from `ObjectProperty.lift`, not postulated. |
| `HomotopyCategory/Bounded/Functor` | object/map computation in `Functor.Homotopy.{Plus, Minus, Bounded}` | Unfold the corresponding full-subcategory lifts. The three `quotientIso` declarations are explicit preimages of `Functor.mapHomotopyCategoryFactors`. |
| `HomotopyCategory/{KInjective,KProjective}/Characterization` | the two `iff_homotopy_zero` criteria | Rewrite Mathlib's right- and left-orthogonal characterizations and identify acyclic quotient objects. |
| `HomotopyCategory/Termwise/BoundedBelow` | `TermsIn.term_mem`, `TermsIn.plus`, `CochainComplex.Plus.TermsIn.quotient_mem_termsIn` | Unfold the bounded-below full-subcategory representatives and verify that the quotient bridge retains both the support bound and every termwise property. |
| `HomotopyCategory/Termwise/BoundedAbove` | `TermsIn.term_mem`, `TermsIn.minus`, `CochainComplex.Minus.TermsIn.quotient_mem_termsIn` | The bounded-above dual: unfold representatives and verify the quotient bridge retains its upper support bound and termwise property. |
| `HomotopyCategory/QuasiIso/Bounded/Refinement` | `Plus.Ambient.exists_quasiIso_to`, `Minus.Ambient.exists_quasiIso_from`, and the two refinement instances | Use lower/upper truncation after transporting eventual homology vanishing across the given quasi-isomorphism; compose the resulting denominator to obtain the required morphism in the ordinary denominator category. Only the supported target/source directions are registered. |
| `HomotopyCategory/DegreewiseSplit/NormalForm` | `DegreewiseSplitModel.triangle_mor₁`, `triangle_mor₂`, `triangle_mor₃`, `triangle_distinguished`, `source_distinguished` | Compute the three model-triangle morphisms and read distinguishedness from the explicit endpoint-normalized comparison. |
| `HomotopyCategory/DegreewiseSplit/NormalForm` | `nonempty_degreewiseSplitModel`, `distinguished_iff_nonempty_degreewiseSplitModel` | Normalize Mathlib's degreewise-split model of a distinguished triangle so that the first and third complexes and both comparison components are identities. |
