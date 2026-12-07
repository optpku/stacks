# API Rationale: Lemma 15.7.2

| Recalled API | Design reason |
|---|---|
| `FiberProductBaseChangeSituation.relativeAdjunction` | Relative base change and pullback form the canonical adjunction for the fiber-product situation. |
| `FiberProductBaseChangeSituation.relativeCounitIso` | The counit is packaged as an isomorphism on compatible relative systems. |
| `FiberProductBaseChangeSituation.relativeRightAdjoint` | The pullback construction is exposed as the right-adjoint functor data. |
| `FiberProductBaseChangeSituation.relativeCounit_isIso` | The property-level theorem lets categorical inference use the counit isomorphism without choosing an inverse explicitly. |

Functor, adjunction, explicit isomorphism, and `IsIso` view are separate categorical layers.
