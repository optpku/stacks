# API Rationale: Lemma 15.127.1

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.KFlat.monoidalCategory` | K-flat resolutions give the derived category its canonical monoidal tensor structure. |
| `DerivedCategory.KFlat.symmetricCategory` | Commutativity of the base ring upgrades the tensor structure to the canonical symmetric structure. |
| `DerivedCategory.DerivedTensor.Right.assoc` | The right-derived tensor associator is exposed explicitly because derived functor transports are not definitionally associative. |
| `DerivedCategory.DerivedTensorProduct.comm` | The commutativity isomorphism supplies the symmetry used by duality and invertibility arguments. |

Monoidal and symmetric instances provide structure; associator and commutor are named coherence
maps.  All arise from the canonical K-flat construction, so the facade introduces no alternative
tensor product or resolution choice.
