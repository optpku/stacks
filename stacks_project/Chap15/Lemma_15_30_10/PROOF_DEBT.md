# Lemma 15.30.10 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsQuasiRegularSequence.append_of_quotient_h1Regular` | Expresses the source induction step directly: a quasi-regular prefix followed by an `H1`-regular quotient tail remains quasi-regular. |

The owner uses the canonical quotient map and list concatenation, so the
chapter introduces no quotient-family data or reindexing choice.
