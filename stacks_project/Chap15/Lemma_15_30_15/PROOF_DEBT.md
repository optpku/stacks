# Lemma 15.30.15 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsQuasiRegularSequence.of_span_eq` | Transports quasi-regularity across a same-length change of generators with equal generated ideal. |
| `RingTheory.Sequence.IsH1RegularSequence.of_span_eq` | Gives the degree-one homology analogue without routing through a stronger predicate. |
| `RingTheory.Sequence.IsKoszulRegularSequence.of_span_eq` | Gives the all-positive-homology analogue. |

Equal family length is retained because it fixes the number of Koszul
generators. The chapter does not manufacture a change-of-basis matrix or a
chosen inverse transformation.
