# API Rationale: Lemma 15.105.15

| Recalled API | Design reason |
|---|---|
| `typed tensorSquareMultiplication specialization of Algebra.IsSeparable.of_tensorSquareMul_flat` | The canonical tensor-square multiplication spelling states the field extension criterion at map level. |
| `typed lmul' specialization of Algebra.IsSeparable.of_tensorSquareMul_flat` | The source notation is checked definitionally against the same owner theorem, avoiding a duplicate result. |
| `Algebra.IsSeparable.of_tensorSquareMul_flat` | The reusable theorem derives the canonical separability class from flatness of multiplication. |

Both typed forms target one owner because the two multiplication maps are equivalent presentations.
Flatness is explicit evidence; separability is a canonical algebra property suitable for inference.
