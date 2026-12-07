# API Rationale: Lemma 15.75.11

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsPerfect.tensor` | Closure of perfect objects under the fixed-right derived tensor product, using the canonical `DerivedTensor.Right.obj` level exposed by the owner. |

Keeping the fixed-right model explicit prevents hidden choices of derived tensor functor in the
source facade.
