# API Rationale: Lemma 15.105.21

| Recalled API | Design reason |
|---|---|
| `Algebra.IsEpi.isIntegrallyClosedIn_of_flat_of_injective_of_weakDimensionLE_one` | The map-level theorem states that a flat injective epimorphism from a weak-dimension-one ring adds no integral elements. |

Flatness and injectivity remain explicit properties of the algebra map, while epimorphy and the weak
dimension bound use canonical typeclass predicates.  Proof-specific simple extensions and
tensor-square maps are encapsulated in the reusable owner.
