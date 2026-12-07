# Remark 15.60.4 (Warning) integration

This facade recalls the explicit change-of-rings counterexample owner. It defines no chapter-local
ring, element, derived object, or comparison proof.

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedTensorChangeOfRings.Counterexample.baseRing` | The polynomial base ring is explicit reusable data, allowing every later computation to share one definitional presentation. |
| `CategoryTheory.DerivedTensorChangeOfRings.Counterexample.targetRing` | The quotient target is a separate data owner so the quotient map and scalar restriction are canonical throughout the example. |
| `CategoryTheory.DerivedTensorChangeOfRings.Counterexample.x` | The first quotient generator is named once because it controls one relation and appears in the Koszul-stage computation. |
| `CategoryTheory.DerivedTensorChangeOfRings.Counterexample.y` | The second generator is independently named to keep the two-variable relation and reverse tensor calculation transparent. |
| `CategoryTheory.DerivedTensorChangeOfRings.Counterexample.quotientObject` | The quotient-derived object has a single degree-zero owner shared by both tensor orders instead of being rebuilt from representatives. |
| `CategoryTheory.DerivedTensorChangeOfRings.Counterexample.regularObject` | The regular comparison object is likewise fixed once, ensuring both routes use definitionally identical derived data. |
| `CategoryTheory.DerivedTensorChangeOfRings.Counterexample.quotientRestrictedTensorRegular_iso_koszulStage` | The first tensor order is normalized to the existing powered-Koszul system, exposing a computable intermediate model. |
| `CategoryTheory.DerivedTensorChangeOfRings.Counterexample.regularRestrictedTensorQuotient_iso_shiftBiproduct` | The reverse order is normalized to a visibly split shifted biproduct, making the obstruction structurally inspectable. |
| `CategoryTheory.DerivedTensorChangeOfRings.Counterexample.not_isomorphic` | The final Prop theorem states the warning directly for the two explicit objects and does not select additional witness data. |

Owner proof units, the `Nontrivial` boundary, and the concrete-data audit remain in the counterexample
leaf's `PROOF_DEBT.md`.
