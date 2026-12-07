# Indexed tensor products under restriction of scalars: proof debt

## API classification

| Declaration | Classification | Design reason |
| --- | --- | --- |
| `PiTensorProduct.RestrictScalars.map` | `promote` | This is the structure-minimal arbitrary-family owner. Each input map already lands in a canonical `RestrictScalars` target, so the raw target carriers need no extra `Module R` or `IsScalarTower` parameters. |
| `PiTensorProduct.restrictScalarsMap` | `compatibility` | Scalar-tower adapter for callers whose raw target family already carries compatible `R`- and `S`-actions. |
| `PiTensorProduct.scalarTowerMap` | `promote` / specialization | This is the identity-family comparison used when one module family already carries a scalar tower. |
| `restrictScalarsMap_factor` | `reuse_existing` / compatibility | The arbitrary-family map factors through Mathlib's `PiTensorProduct.map` and the canonical scalar-tower comparison, so downstream naturality proofs do not repeat pure-tensor extensionality. |
| `restrictScalarsMap_surjective` | `promote` / generalize | `Nonempty ι` is the mathematical condition needed to absorb an `S`-scalar into one tensor slot; no `Fin n` or numeric positivity is built into the owner theorem. |

## Concrete-data audit

All maps are built from `PiTensorProduct.lift`, `PiTensorProduct.tprod`, and
Mathlib's canonical `RestrictScalars` module. They contain no choices and do not
depend on `sorryAx`.

## Exact proof-unit manifest

The following theorem bodies are exactly `:= sorry`:

1. `PiTensorProduct.restrictScalarsMap_tprod`
2. `PiTensorProduct.restrictScalarsMap_surjective`

Both obligations are proposition-valued. No proof unit constructs a linear map
or an instance.
