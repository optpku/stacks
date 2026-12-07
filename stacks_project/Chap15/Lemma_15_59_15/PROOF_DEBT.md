# Lemma 15.59.15 integration

This facade recalls model-parametrized fixed-right associativity and all three naturality directions;
it introduces no local model or proof debt.

| Recalled API | Design reason |
|---|---|
| `DerivedTensor.Right.tensorAssoc` | The functor-level comparison remains parameterized by an explicit tensor model `T`, so the library does not select a global derived-tensor realization. |
| `DerivedTensor.Right.assoc` | The objectwise component is a dedicated view of the same comparison, avoiding repeated natural-isomorphism component projections in formulas. |
| `DerivedTensor.Right.assoc_hom_naturality` | Hom naturality in the left variable is oriented for forward rewriting at call sites and does not bundle unrelated variance directions. |
| `DerivedTensor.Right.assoc_inv_naturality` | The inverse left-variable formula is separate because rewriting through the inverse associator is common and is not obtained by definitional reduction. |
| `DerivedTensor.Right.assoc_hom_naturality_middle` | Middle-variable hom naturality explicitly retains the closed model that determines the induced maps, keeping model dependence visible. |
| `DerivedTensor.Right.assoc_inv_naturality_middle` | The inverse middle-variable formula provides the opposite rewrite orientation without asking callers to cancel isomorphisms manually. |
| `DerivedTensor.Right.assoc_hom_naturality_right` | Right-variable hom naturality is isolated because this slot changes the fixed-right model input and has distinct transport obligations. |
| `DerivedTensor.Right.assoc_inv_naturality_right` | The inverse right-variable law completes the six rewrite views while preserving the same explicit-model boundary. |

Owner proof units and concrete-data discipline are recorded in the associativity leaf debt file.
