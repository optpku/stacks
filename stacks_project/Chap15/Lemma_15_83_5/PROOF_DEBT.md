# API Rationale: Lemma 15.83.5

| Recalled API | Design reason |
|---|---|
| `Algebra.isPerfectRingMap_of_finiteType_of_isRegularRing_of_finiteDimension` | Perfectness criterion that keeps finite type, regularity, and finite Krull dimension visible as the exact sufficient hypotheses. |

The theorem is an explicit proposition rather than a global instance because the finite-dimensional
regular presentation is a proof input, not universally canonical structure on every map.
