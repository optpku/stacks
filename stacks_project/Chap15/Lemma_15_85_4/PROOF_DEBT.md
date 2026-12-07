# API Rationale: Lemma 15.85.4

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.TwoTermMorphism.comparison_bijective` | Fully-faithful comparison stated as bijectivity for direct lifting and uniqueness use. |
| `CategoryTheory.DerivedCategory.TwoTermMorphism.extOne_precomposition_eq_zero_iff` | Degree-one Ext vanishing reduced to a concrete degree-zero homotopy condition. |
| `CategoryTheory.DerivedCategory.TwoTermMorphism.exists_representative_with_negTwo` | Existential representative theorem with a prescribed degree-`-2` component. |
| `CategoryTheory.DerivedCategory.TwoTermMorphism.representatives_homotopic` | Two-step homotopy uniqueness proposition for chosen representatives. |
| `CategoryTheory.DerivedCategory.TwoTermMorphism.negTwoCocycleToShift` | Explicit map converting a degree-`-2` cocycle into the corresponding shifted morphism. |
| `CategoryTheory.DerivedCategory.TwoTermMorphism.negTwoProjection` | Explicit projection extracting the degree-`-2` component used by the lifting criterion. |

The two concrete maps are data owners; existence and homotopy comparison remain propositions.
This separation prevents a proof of surjectivity from selecting a noncanonical representative.
