# API Rationale: Lemma 15.81.10

| Recalled API | Design reason |
|---|---|
| `Module.finitePresentationRelativeTo_left_of_prod` | Retrieves relative finite presentation of the left summand from the binary product. |
| `Module.finitePresentationRelativeTo_right_of_prod` | Symmetric theorem for the right summand. |

Both orientations are exposed to avoid coercion-heavy swaps of a product module in source proofs.
