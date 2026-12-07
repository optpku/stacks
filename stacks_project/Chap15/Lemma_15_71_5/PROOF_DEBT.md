# Lemma 15.71.5 integration

| Recalled API | Design reason |
| --- | --- |
| `Module.IsIdealProjective.of_le_annihilator` | Source-facing predicate consequence: scalar actions from the annihilator are zero and factor through zero. |
| `Module.projectiveFactorIdeal.annihilator_le` | Strong ideal inclusion from which every chosen-ideal consequence follows. |

Both APIs work already over a commutative semiring; no ring or finiteness assumption is added.
