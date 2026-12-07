# Characteristic-zero geometric reducedness proof debt

This leaf records the field-extension specialization of geometric
reducedness in characteristic zero.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `Algebra.IsGeometricallyReduced.of_charZero` | 5/5 | It packages the standard separability consequence of characteristic zero in the exact `Algebra.IsGeometricallyReduced` namespace, so field-extension consumers need only the canonical field/algebra/characteristic instances. |

Both fields and the algebra structure remain explicit through instances, and
`CharZero k` is required only on the base.  No perfectness, finite type, or
finite extension assumption is added.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Nilpotent/GeometricallyReduced/CharZero.lean` | `Algebra.IsGeometricallyReduced.of_charZero` | `:= sorry` | pending |
