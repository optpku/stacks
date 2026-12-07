# Lemma 15.61.5 integration

This facade recalls the asymmetric factor maps, their flatness bridge, and derived-extension
comparison. All map data remains explicit and there is no local proof debt.

| Recalled API | Design reason |
|---|---|
| `DerivedExtension.FlatBaseChange.homologyComparison_isIso` | The final theorem states only invertibility of the canonical homology comparison after consuming the required flatness facts; it does not choose inverse data. |
| `DerivedExtension.FlatBaseChange.productMap` | The product map is explicit reusable data because its flatness is useful independently of derived homology. |
| `DerivedExtension.FlatBaseChange.leftBaseChangeMap` | The normalized left-factor map is named separately since the two base changes are asymmetric and cannot be recovered by a definitional swap. |
| `DerivedExtension.FlatBaseChange.productMap_flat_of_baseChange` | This bridge isolates the precise flatness deduction from the two normalized factors, keeping it reusable before invoking the homology theorem. |
