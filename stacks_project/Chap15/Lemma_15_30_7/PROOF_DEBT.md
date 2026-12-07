# Lemma 15.30.7 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.Regularity.local_tfae` | Packages the four module-valued regularity conditions in source order under exactly the local Noetherian, finite, nonzero, and maximal-ideal hypotheses. |
| `RingTheory.Sequence.Regularity.localSequence_tfae` | Gives the regular-module specialization without asking clients to synthesize self-module finiteness and nontriviality manually. |

`List.TFAE` lets consumers select only the direction they need and avoids six
duplicated pairwise equivalences.
