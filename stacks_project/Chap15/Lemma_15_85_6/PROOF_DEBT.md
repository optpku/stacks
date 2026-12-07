# API Rationale: Lemma 15.85.6

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.IsTwoTermRepresentative.extension_truncGE` | Scalar-extension theorem whose truncation records exactly the degrees controlled by a flat degree-zero term. |

The result transports an explicitly supplied representative; it does not infer or choose a new
two-term model from the derived object alone.
