# Proof debt: fixed-point orbit-polynomial coefficients

The concrete coefficient `FixedPoints.charpolyCoeff` is defined directly from Mathlib's
`MulSemiringAction.charpoly`; it does not hide a chosen polynomial or representative.  Its
fixedness field uses the canonical theorem `MulSemiringAction.smul_coeff_charpoly`.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `FixedPoints.coe_charpolyCoeff` | `:= sorry` | pending |
| `FixedPoints.smul_charpolyCoeff` | `:= sorry` | pending |
| `FixedPoints.charpolyCoeff_mem` | `:= sorry` | pending |

The first two rows are projection glue.  The final row follows the source proof for tag `0H34`:
induct on a finite ideal-span presentation of `x`, expand the orbit product after adding one
`J`-multiple, and observe that every nonconstant correction coefficient contains a positive power
of an element of `J`.  It must not be replaced by an extension-contraction argument, since such an
equality is unavailable for a general finite group action.
