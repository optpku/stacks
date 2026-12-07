# Lemma 15.30.11 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsH1RegularSequence.append_of_quotient` | Owns the forward concatenation theorem for an `H1`-regular prefix and quotient-regular tail at the canonical `Fin.append` family. |

Keeping this direction atomic lets later clients use it without importing the
converse tail theorem or unpacking a bundled equivalence.
