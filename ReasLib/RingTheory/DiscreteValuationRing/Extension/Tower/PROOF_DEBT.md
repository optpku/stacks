# DVR extension tower proof debt

This leaf owns multiplicativity of the two basic DVR extension invariants for Stacks tag `0BRL`.

## API design

The composite `IsExtensionOfDiscreteValuationRings A C` and the composite finite-dimensional
residue-field instance are scoped inside each result. No global tower instance, uniformizer, or
residue basis is selected. Ramification and residue degree remain separate theorem units because
downstream arguments commonly use only one invariant.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_algebra_tower` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.residueDegree_algebra_tower` | `:= sorry` | pending |

The first unit transports Mathlib's ideal-level `ramificationIdx_tower` through the extension
interface. The second is the field-tower dimension identity `Module.finrank_mul_finrank`.
