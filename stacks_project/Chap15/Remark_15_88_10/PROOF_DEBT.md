# API Rationale: Remark 15.88.10

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.tensorRight` | Explicit composite functor: constant diagram, fixed-right derived tensor, then total derived inverse limit. |
| `CategoryTheory.DerivedLimit.tensorRight_commShift` | Named shift comparison for the composite. |
| `CategoryTheory.DerivedLimit.tensorRight_isTriangulated` | Triangulatedness theorem for the fixed-right composite. |

The composite functor is concrete data; shift coherence and exactness are separate laws so no
chapter-local triangulated instance is required.
