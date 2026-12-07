# Lemma 15.30.3 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.isH1RegularOn_of_isKoszulRegularOn` | Projects vanishing in every positive degree to the exact degree-one condition without strengthening hypotheses. |
| `RingTheory.Sequence.isH1RegularSequence_of_isKoszulRegularSequence` | Supplies the regular-module specialization as a separate ergonomic theorem. |

Keeping both module- and ring-valued statements in the owner prevents the
chapter from rebuilding the regular-module instance or unfolding homology.
