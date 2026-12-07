# Lemma 15.60.1 integration

The chapter file recalls the canonical change-of-rings tensor functor, exactness, and objectwise
factorization.

## API design reasons

| Recalled API | Design reason |
|---|---|
| `derivedTensorChangeOfRings` | Keeps the ring homomorphism explicit and composes existing scalar-extension and tensor owners. |
| `derivedTensorChangeOfRings_isTriangulated` | Exposes exactness as a standard functor proposition. |
| `derivedTensorChangeOfRingsObjIso` | Shows the scalar-extension factorization at one object without unfolding functor composition. |
| `derivedTensorChangeOfRings_commShift` | Reuses the compositional shift structure. |

The source has no proof unit. Owner design and the four deferred proposition proofs are recorded in
the ChangeOfRings debt file.
