# API Rationale: Lemma 15.75.15

| Recalled API | Design reason |
|---|---|
| `Perfect.Duality.dual` | Canonical derived dual object for a perfect complex. |
| `Perfect.Duality.dualMap` | Contravariant map on the canonical dual construction. |
| `Perfect.Duality.selectedDual` | Closed-owner dual view when a particular monoidal closed structure is selected. |
| `Perfect.Duality.selectedDualMap` | Map-level companion for the selected dual view. |
| `Perfect.Duality.IsPerfect.dual_isPerfect` | Perfectness of the canonical dual. |
| `Perfect.Duality.IsPerfect.isRightDualizable` | Categorical dualizability consequence used by tensor/Hom comparisons. |
| `Perfect.Duality.IsPerfect.selectedDual_isPerfect` | Perfectness of the selected closed-owner dual. |
| `Perfect.Duality.bidualComparison` | Canonical map from an object to its bidual. |
| `Perfect.Duality.bidualIso` | Bundles biduality into an isomorphism under perfectness. |
| `Perfect.Duality.tensorComparison` | Tensor-to-internal-Hom comparison map. |
| `Perfect.Duality.tensorIso` | Isomorphism form of the tensor/Hom comparison. |
| `Perfect.Duality.tensorExtZeroEquiv` | Degree-zero tensor/Ext equivalence in the source orientation. |

The owner separates canonical and selected duals and keeps all comparison maps explicit; this
facade only recalls them and introduces no hidden dual choice.
