# Proof Debt: Filtered-Colimit Ext Criteria

This owner leaf contains only proposition-valued comparison and characterization results. The
derived Ext functor and the filtered-colimit comparison morphisms are canonical existing data; no
carrier, map, or chosen approximation is introduced with `sorry`.

Every theorem below has body exactly `:= sorry` in the statement stage.

## API design

| API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.FilteredColimitExtCriterion` | Packages the strict-degree isomorphisms and boundary monomorphism with the required universal quantification over filtered diagrams. It is a `Prop` abbreviation, so it introduces no comparison data. |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.extFilteredColimitComparison_isIso` | Keeps the open range `n < -m` separate because the comparison is invertible there, which is stronger than the boundary conclusion. |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.extFilteredColimitComparison_mono` | Exposes the sharp boundary behavior at `n = -m` without pretending that the comparison is invertible. |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.filteredColimitExtCriterion` | Provides the reusable bundled forward implication so consumers do not repeat the two degree cases. |
| `CategoryTheory.DerivedCategory.Minus.FilteredColimitExtCriterion` | Reuses the same condition for `D^-` through `K.obj`; an abbreviation avoids a second, potentially divergent definition. |
| `CategoryTheory.DerivedCategory.Minus.isMPseudoCoherent_iff_filteredColimitExt` | Places the converse only on bounded-above objects, exactly where the induction on the top nonzero homology degree is available. |

| Declaration | Proof strategy |
|---|---|
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.extFilteredColimitComparison_isIso` | Replace the pseudo-coherent source by a bounded finite-free approximation below the cutoff, compute Ext by its Hom complex, and use exactness of filtered colimits. |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.extFilteredColimitComparison_mono` | At the boundary degree, use the long exact Ext sequence to reduce injectivity to the invertible comparison for the finite-free approximation. |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.filteredColimitExtCriterion` | Combine the strict-degree isomorphisms and boundary monomorphism for every filtered diagram. |
| `CategoryTheory.DerivedCategory.Minus.isMPseudoCoherent_iff_filteredColimitExt` | Use the preceding criterion forward; conversely induct on the top nonzero homology degree, extract finite generation from the boundary comparison, and lower the bound using a finite-free cover and its cone. |

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/PseudoCoherent/FilteredColimitExt.lean`
have body exactly `:= sorry`:

- `CategoryTheory.DerivedCategory.IsMPseudoCoherent.extFilteredColimitComparison_isIso`
- `CategoryTheory.DerivedCategory.IsMPseudoCoherent.extFilteredColimitComparison_mono`
- `CategoryTheory.DerivedCategory.IsMPseudoCoherent.filteredColimitExtCriterion`
- `CategoryTheory.DerivedCategory.Minus.isMPseudoCoherent_iff_filteredColimitExt`
