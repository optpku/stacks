# API Rationale: Lemma 15.119.7

| Recalled API | Design reason |
|---|---|
| `ModuleCat.K0.Projective.det` | Determinant descends to a homomorphism from projective K-theory to the Picard group. |
| `ModuleCat.K0.Projective.detClass` | The class-level map is defined on a projective module before quotienting by K-theory relations. |
| `ModuleCat.K0.Projective.relations_le_ker_det` | Exact-sequence relations lie in the kernel, the well-definedness fact required for quotient descent. |
| `ModuleCat.K0.Projective.det_of` | The generator formula computes the K-theory determinant on an actual projective module. |

Class map, relation proof, quotient homomorphism, and generator formula are distinct layers of the
Grothendieck-group API.  Determinant lines land in the Picard group without choosing their
trivializations.
