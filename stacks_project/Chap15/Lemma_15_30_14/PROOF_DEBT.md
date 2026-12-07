# Lemma 15.30.14 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsKoszulRegularSequence.quotient_tail` | Extracts Koszul regularity of the quotient tail when the prefix and concatenated family are Koszul-regular. |

The owner keeps the converse direction independently reusable and avoids a
chapter-local quotient-family or `Fin` equivalence.
