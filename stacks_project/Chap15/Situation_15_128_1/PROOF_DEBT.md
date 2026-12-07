# API Rationale: Situation 15.128.1

| Recalled API | Design reason |
|---|---|
| `Module.ClosedPointFiber` | The fiber at a closed point is named as the canonical residue-field tensor product of the module. |
| `Module.ClosedFiber.finiteDimensional_of_finitePresentation` | Finite presentation of the module gives finite-dimensionality of every closed fiber. |
| `Module.ClosedFiber.mk` | The canonical map sends a module section to its class in the closed fiber. |
| `Module.ClosedFiber.residueFieldAlgEquiv` | The residue field used by the local presentation is canonically identified with the ideal residue field. |
| `Module.ClosedFiber.tensorEquiv` | The tensor-model comparison identifies equivalent presentations of the fiber without choosing bases. |

Fiber carrier, canonical section map, finiteness, and presentation equivalences are separate APIs.
All comparisons use canonical residue fields and tensor products; no fiber basis is selected.
