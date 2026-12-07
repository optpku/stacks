# Complete-local formally smooth lifts: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `exists_completeLocal_formallySmooth_lift_with_closedFiber` | Packages the lifted complete local algebra, its local structure map, prescribed closed-fiber equivalence, and adic formal smoothness as the source existence theorem. |

The result uses `Type (max u v)` so the new algebra can contain data from both
input universes without a hidden `ULift`. All rings, instances, the algebra map,
and the fiber equivalence remain inside `Exists`; the source genuinely asserts
existence and does not specify a canonical lift, so no global structure is
chosen at statement stage.

## Exact proof-unit manifest

The declaration `exists_completeLocal_formallySmooth_lift_with_closedFiber`
in `ReasLib/RingTheory/Completion/FormallySmoothLift.lean` has body exactly
`:= sorry`.
