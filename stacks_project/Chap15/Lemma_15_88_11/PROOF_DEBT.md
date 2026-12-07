# API Rationale: Lemma 15.88.11

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.tensorLeft` | Explicit fixed-left tensor-derived-limit composite functor. |
| `CategoryTheory.DerivedLimit.tensorLeft_commShift` | Shift comparison for that composite. |
| `CategoryTheory.DerivedLimit.tensorLeft_isTriangulated` | Triangulatedness owner. |
| `CategoryTheory.DerivedLimit.tensorLeft_map_distinguished` | Direct distinguished-triangle image theorem for consumers working at the triangle level. |

The triangle theorem complements the bundled triangulatedness interface and avoids repeated
instance extraction in source-facing proofs.
