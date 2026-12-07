# Lemma 15.33.4 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Algebra.Presentation.IsRelativeGlobalCompleteIntersection.naive_relations_isKoszulRegularSequence` | States regularity for the displayed finite relation family of the exact naive presentation used by the source. |

The API returns the reusable sequence predicate directly and does not replace
the source presentation with an existentially chosen one.
