# API Rationale: Lemma 15.105.12

| Recalled API | Design reason |
|---|---|
| `typed differential specialization of Algebra.FormallyUnramified.of_tensorSquareMul_flat` | The source check projects subsingleton Kähler differentials from the canonical formally-unramified conclusion. |
| `Algebra.FormallyUnramified.of_tensorSquareMul_flat` | The owner theorem states the stronger standard algebra property from flatness of tensor-square multiplication. |

Formal unramifiedness is the reusable root; the differential statement is a source-facing field
projection.  The multiplication map is explicit because its flatness is proof data, not a canonical
instance.
