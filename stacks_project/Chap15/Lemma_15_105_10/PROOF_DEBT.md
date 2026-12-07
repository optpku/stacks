# API Rationale: Lemma 15.105.10

| Recalled API | Design reason |
|---|---|
| `Algebra.TensorSquare.flat_of_faithfullyFlat` | Tensor-square multiplication flatness descends at map level along the exact faithfully-flat hypothesis. |
| `Algebra.WeaklyEtale.of_faithfullyFlat` | The weakly-etale descent theorem combines that primitive with faithfully-flat descent of algebra flatness. |

Separating the tensor-square statement exposes the actual descent mechanism.  The class companion is
the ergonomic endpoint and introduces no finite-presentation assumption.
