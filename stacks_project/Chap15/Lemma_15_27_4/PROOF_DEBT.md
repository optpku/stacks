# Lemma 15.27.4 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `CategoryTheory.PNatInverseSystem.tensorLimitComparison_bijective` | Isolates the finite-test-module tensor/limit comparison without choosing an inverse. |
| `CategoryTheory.PNatInverseSystem.limit_flat` | Records the final flatness consequence for the inverse limit. |

Stage module and scalar-tower structures are canonical instance families.
Stagewise flatness and transition surjectivity are explicit hypotheses because
they are properties of the selected inverse system, not globally inferable
structure.
