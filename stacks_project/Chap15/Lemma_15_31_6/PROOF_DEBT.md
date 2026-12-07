# Lemma 15.31.6 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsQuasiRegularSequence.smoothQuotient_of_locallyNilpotent` | States smooth deformation directly for the canonical quotient, reusing the same reduced quasi-regular family as the flat theorem. |

Ambient flatness and finite presentation remain canonical assumptions on the
base algebra, while closed-fiber smoothness is the exact reusable property.
The chapter adds no chosen localization neighborhood or fiber equivalence.
