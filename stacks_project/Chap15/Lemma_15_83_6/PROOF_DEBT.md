# API Rationale: Lemma 15.83.6

| Recalled API | Design reason |
|---|---|
| `RingHom.IsLocalCompleteIntersection.isPerfectRingMap` | Proposition-level implication available directly from an explicit local complete-intersection witness. |
| `RingHom.IsLocalCompleteIntersection.instIsPerfectRingMap` | Canonical instance for downstream APIs whose perfect-map premise is typeclass-driven. |

The theorem and instance serve different call sites without duplicating the polynomial-presentation
or Koszul-resolution proof infrastructure.  Both stay in the source property namespace for dot use.
