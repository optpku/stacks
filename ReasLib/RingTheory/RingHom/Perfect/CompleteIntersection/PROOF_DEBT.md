# Proof Debt: Local Complete Intersections Are Perfect

| API | Proof route |
|---|---|
| `RingHom.IsLocalCompleteIntersection.isPerfectRingMap` | Resolve the Koszul kernel in a finite polynomial presentation and apply the perfect-presentation criterion. |
| `RingHom.IsLocalCompleteIntersection.instIsPerfectRingMap` | Expose the preceding implication as the canonical typeclass instance. |

Both declarations are proposition-valued. The local-complete-intersection presentation and its
Koszul data remain owned by the existing ring-hom property rather than being reselected here.
