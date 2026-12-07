# Proof Debt: Flatness of Adic Completion

Mathlib owns the canonical flat module instance
`AdicCompletion.flat_of_isNoetherian`.  This module has one temporary
Prop-valued compatibility proof.

| Proof unit | Required mathematical content |
|---|---|
| `adicCompletion_algebraMap_flat` | Convert `AdicCompletion.flat_of_isNoetherian` with `RingHom.flat_algebraMap_iff`; remove this bridge after the remaining legacy consumers migrate. |

