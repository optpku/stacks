# Lemma 15.28.5 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.scalarHomotopyZero` | Provides the complete source-facing homotopy from scalar multiplication to zero. |
| `KoszulComplex.leftWedge` | Exposes the explicit degreewise map underlying that homotopy. |
| `KoszulComplex.leftWedgeHomotopyComponent` | Packages those maps with the downward complex-shape indices. |
| `KoszulComplex.smulId_eq_nullHomotopicMap` | Records the endpoint equality that turns the component homotopy into the stated scalar homotopy. |

The homotopy is explicit left-wedge data; only its endpoint identity is
proposition-valued proof debt.
