# Proof debt: quotients of fixed-point subrings

The extension ideal, quotient action, fixed-point codomain, equivariant quotient map, and two
factorization maps are explicit data.  Their computational carriers are built from `Ideal.map`,
`Ideal.Quotient.action`, `Ideal.Quotient.mkHom`, `Ideal.Quotient.fixedPointsMap`, and
`Ideal.quotientMap`; pending axioms occur only in stability, computation, and theorem fields.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `FixedPoints.Quotient.ideal_isStable` | `:= sorry` | pending |
| `FixedPoints.Quotient.ideal_smul` | `:= sorry` | pending |
| `FixedPoints.Quotient.mapOfLE_mk` | `:= sorry` | pending |
| `FixedPoints.Quotient.mapOfLE_comp_mk` | `:= sorry` | pending |
| `FixedPoints.Quotient.map_mk` | `:= sorry` | pending |
| `FixedPoints.Quotient.map_comp_mk` | `:= sorry` | pending |
| `FixedPoints.Quotient.exists_monic` | `:= sorry` | pending |
| `FixedPoints.Quotient.kernel_pow` | `:= sorry` | pending |
| `FixedPoints.Quotient.isGenerated` | `:= sorry` | pending |
| `FixedPoints.Quotient.isIntegral` | `:= sorry` | pending |

`kernel_pow` is the substantive coefficient argument.  It uses tag `0H34` through
`FixedPoints.charpolyCoeff_mem`; it must compare the orbit polynomial coefficientwise rather than
assume extension-contraction equality for an arbitrary finite group action.
