# Lemma 15.30.2 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsWeaklyRegular.isKoszulRegularOn` | Bridges the ordered-list predicate to its canonical `List.get` finite family while retaining module coefficients. |
| `RingTheory.Sequence.IsRegular.isKoszulRegularOn` | Gives the stronger regular-list specialization directly, avoiding repeated weakening at call sites. |

The conversion preserves the list order and length and makes no chosen
enumeration or chapter-local family definition.
