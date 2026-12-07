# API Rationale: Remark 15.72.7

| Recalled API | Design reason |
|---|---|
| `Module.Iterated.component_tmul_single_apply` | Exact diagonal comparison between the abstract map and signed nested evaluation. |
| `Module.Iterated.component_factor` | Exposes how the full component factors through raw coordinates and projections. |
| `Module.Iterated.component_tmul_single_apply_of_ne` | Records off-diagonal vanishing for a single inner coordinate. |
| `Module.Iterated.coordinate_sign` | Identifies the abstract braiding sign with the direct source sign. |

Together these four APIs state equality coordinatewise without creating a second complex-level
comparison map.
