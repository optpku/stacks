# API Rationale: Definition 15.83.1

| Recalled API | Design reason |
|---|---|
| `RingHom.IsPseudoCoherentRingMap` | Intrinsic map-level predicate, so it applies to arbitrary commutative ring homomorphisms without first choosing an `Algebra` instance. |
| `RingHom.IsPerfectRingMap` | Intrinsic perfect-map predicate in the same `RingHom` layer. |
| `RingHom.isPerfectRingMap_iff_isPseudoCoherentRingMap_and_hasFiniteTorDimension` | Source-facing decomposition of perfectness into its two independently reusable components. |

The iff is a characterization rather than a second definition.  Keeping both predicates map-level
avoids ambiguity when several algebra structures are available.
