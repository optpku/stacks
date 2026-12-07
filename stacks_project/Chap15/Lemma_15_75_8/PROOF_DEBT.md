# API Rationale: Lemma 15.75.8

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsPerfect.restrictScalars` | Map-level restriction-of-scalars theorem that keeps the ring homomorphism and target module explicit, rather than relying on an ambient algebra instance. |

The facade preserves the source claim while the owner handles the finite-type and perfectness
hypotheses.
