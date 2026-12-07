# Lemma 15.30.4 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsH1RegularOn.snoc_mul` | States closure under multiplying two possible last entries at the weakest degree-one, module-valued level. |
| `RingTheory.Sequence.IsKoszulRegularOn.snoc_mul` | Exposes the all-positive-homology companion directly rather than requiring clients to reconstruct it degreewise. |

Both APIs use the canonical `Fin`-family snoc operation and introduce no
reindexing equivalence or selected factorization.
