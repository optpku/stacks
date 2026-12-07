# Lemma 15.31.3 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.Homology.H1.BaseChange.map` | Fixes the actual first-homology comparison as the adjoint of the explicit restricted low-degree model map. |
| `KoszulComplex.Homology.H1.BaseChange.map_surjective` | Gives the source quotient-flat surjectivity statement without requiring clients to mention outgoing cokernels. |
| `KoszulComplex.Homology.H1.BaseChange.map_epi` | Exposes the corresponding categorical epi instance for later homological use. |

The chapter adds no scalar-action pins or alternate comparison morphism.
