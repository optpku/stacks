# API Rationale: Lemma 15.83.2

| Recalled API | Design reason |
|---|---|
| `RingHom.isPerfectRingMap_iff_hasPerfectPolynomialPresentation` | Map-level polynomial-presentation criterion, independent of a chosen algebra structure. |
| `Algebra.isPerfectRingMap_iff_hasPerfectPolynomialPresentation` | Ergonomic algebra-map specialization for the common tower-based calling convention. |

The map-level theorem is canonical; the algebra companion is deliberately thin and prevents each
consumer from spelling out `algebraMap` and transporting the presentation data.
