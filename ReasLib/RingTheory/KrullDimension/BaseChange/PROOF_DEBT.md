# Proof debt: finite-type field base change

This leaf owns one field-extension equality and intentionally does not expose
a presentation or a chosen finite generating set.  The tensor product remains
Mathlib's canonical base-change carrier.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Algebra.FiniteType.ringKrullDim_tensorProduct_eq_of_fieldExtension` | Source-faithful dimension equality for a finite-type `k`-algebra after arbitrary field extension `K/k`; finite type is an explicit class because it is the actual hypothesis used by the theorem. | `:= sorry` |

No `Nontrivial` or noetherian parameter is added: the field and finite-type
assumptions already carry the intended scope.

## Proof-unit manifest

1. `Algebra.FiniteType.ringKrullDim_tensorProduct_eq_of_fieldExtension` --
   `ReasLib/RingTheory/KrullDimension/BaseChange.lean`.
