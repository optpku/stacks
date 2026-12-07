# API Rationale: Lemma 15.74.4

| Recalled API | Design reason |
|---|---|
| `InternalHom.compOf` | Canonical composition morphism for derived internal-Hom objects. |
| `InternalHom.mapOf` | Functorial map on an internal-Hom object, kept separate from composition. |
| `InternalHom.tensorMapOf` | Tensor-side transport used to compare composition with the fixed-right tensor model. |
| `InternalHom.compOf_natural_target` | Target naturality of the composition morphism. |
| `InternalHom.compOf_natural_source` | Source naturality of the composition morphism. |
| `InternalHom.compOf_natural_middle` | Middle-variable naturality, completing the three-variable API. |

The owner exposes map, tensor, and composition layers independently so downstream proofs can use the
weakest bridge.  This chapter only recalls those declarations.
