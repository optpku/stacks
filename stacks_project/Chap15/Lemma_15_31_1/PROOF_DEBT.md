# Lemma 15.31.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.isZero_of_isKoszulRegularSequence` | Matches the source concentration theorem directly on the canonical extended alternating Cech complex. |
| `LocalizedModule.Away.Cech.Alternating.extended` | Identifies the concrete complex appearing in the conclusion. |
| `RingTheory.Sequence.IsKoszulRegularSequence` | Uses the neutral finite-family regularity predicate instead of a chapter-local condition. |

The chapter does not repeat the powered-Koszul comparison or introduce a
second complex/reindexing owner.
