# Definition 15.26.1 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `AffineBlowupChart.strictTransform` | The reusable owner presents the strict transform transparently as the chartwise tensor quotient by power torsion, so the chapter does not introduce a second wrapper type. |
| `AffineBlowupChart.instAddCommGroupStrictTransform` | Records the canonical additive quotient structure. |
| `AffineBlowupChart.instModuleStrictTransform` | Makes the affine chart the primary scalar ring used by Fitting and local-freeness APIs. |
| `AffineBlowupChart.instModuleBaseStrictTransform` | Supplies the separate restriction-of-scalars view needed by later base-change arguments. |

The chart center `I`, parameter `a : I`, and module `M` remain explicit
mathematical inputs.  The local instances inside the owner are only
definitional pins aligning tensor and quotient structures.
