# Proof Debt: Tensor Comparison for Hom and Ext

The degree-zero tensor class and the Hom and Ext comparison morphisms are explicit canonical data.
Their carrier maps are not selected by `sorry`; only the three proposition-valued comparison
results below remain deferred in the statement stage.

## API design

| API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.Ext.TensorComparison.degreeZeroTensorClass` | Bundles the map `n |-> n tensor l` as a degree-zero Ext class, the input required by Yoneda composition in every higher degree. |
| `CategoryTheory.ModuleCat.Ext.TensorComparison.extComparison` | Owns the canonical comparison morphism in arbitrary Ext degree, independently of any finiteness theorem. |
| `CategoryTheory.ModuleCat.Ext.TensorComparison.homComparison` | Gives the direct Hom-level comparison with a transparent linear-map implementation; it is useful without identifying Hom with degree-zero Ext. |
| `CategoryTheory.ModuleCat.Ext.TensorComparison.rTensorHomToHomRTensor_bijective_of_finitePresentation` | Isolates the linear-algebra engine and states the weakest reusable conclusion before categorical wrapping. |
| `CategoryTheory.ModuleCat.Ext.TensorComparison.homComparison_isIso_of_finitePresentation` | Converts the raw bijection into the `ModuleCat` `IsIso` interface expected by categorical consumers. |
| `CategoryTheory.ModuleCat.Ext.TensorComparison.extComparison_isIso_of_isMPseudoCoherent` | Records precisely the range `i < m` supplied by `(-m)`-pseudo-coherence; flatness belongs to the tensor factor and is kept as canonical instance data. |

| Declaration | Proof strategy |
|---|---|
| `CategoryTheory.ModuleCat.Ext.TensorComparison.rTensorHomToHomRTensor_bijective_of_finitePresentation` | Use a finite free presentation of the source, exactness after tensoring by the flat factor, and the finite-projective tensor-Hom equivalence on the presentation terms. |
| `CategoryTheory.ModuleCat.Ext.TensorComparison.homComparison_isIso_of_finitePresentation` | Conjugate the raw tensor-Hom bijection by the canonical Hom linear equivalences and apply the `ModuleCat` bijective-isomorphism criterion. |
| `CategoryTheory.ModuleCat.Ext.TensorComparison.extComparison_isIso_of_isMPseudoCoherent` | Compare finite-free resolution Hom complexes through the pseudo-coherent range, use flat tensor exactness on cohomology, and identify the resulting map with the explicit Yoneda-product comparison. |

## Proof-unit manifest

The following declarations in `ReasLib/Algebra/Category/ModuleCat/Ext/TensorComparison.lean`
have body exactly `:= sorry`:

- `CategoryTheory.ModuleCat.Ext.TensorComparison.rTensorHomToHomRTensor_bijective_of_finitePresentation`
- `CategoryTheory.ModuleCat.Ext.TensorComparison.homComparison_isIso_of_finitePresentation`
- `CategoryTheory.ModuleCat.Ext.TensorComparison.extComparison_isIso_of_isMPseudoCoherent`

The three comparison data declarations are explicit definitions. Their axiom audit distinguishes
any inherited owner debt from the three direct proposition-valued proof units above.
