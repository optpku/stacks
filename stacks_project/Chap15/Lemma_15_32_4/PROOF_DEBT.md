# Lemma 15.32.4 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Ideal.IsKoszulRegularIdeal.of_faithfullyFlat` | Gives map-level descent for the all-positive-homology ideal condition. |
| `Ideal.IsH1RegularIdeal.of_faithfullyFlat` | Keeps the degree-one descent result separately available under its weaker premise. |
| `Ideal.IsQuasiRegularIdeal.of_faithfullyFlat` | Gives descent at the associated-graded level without routing through a stronger condition. |

Each theorem uses the literal mapped ideal and an explicit faithfully flat ring
homomorphism, so the chapter needs no temporary algebra instance.
