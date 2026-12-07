# Lemma 15.30.13 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsKoszulRegularSequence.append_of_quotient` | Gives the all-positive-homology concatenation theorem directly on the canonical appended finite family. |

The theorem remains separate from its converse and from the degree-one
variant, allowing downstream proofs to request precisely the needed strength.
