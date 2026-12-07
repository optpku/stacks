# Proof debt: spectral consequences for invariant ideal quotients

| Declaration | Proof body | Status |
| --- | --- | --- |
| `Ideal.Quotient.FixedPoints.map_isGenerated` | `:= sorry` | pending |
| `Ideal.Quotient.FixedPoints.map_isIntegral` | `:= sorry` | pending |
| `Ideal.Quotient.FixedPoints.map_isHomeomorph` | `:= sorry` | pending |
| `Ideal.Quotient.FixedPoints.map_residueField` | `:= sorry` | pending |
| `Ideal.Quotient.FixedPoints.map_spec` | `:= sorry` | pending |

The first row is the substantive finite-group step: descend the orbit polynomial supplied by
`MulSemiringActionHom.exists_monic_map_eq_orbit` through the fixed-subring quotient.  The next
three rows are canonical consequences of `RingHom.ShiftPower.IsGenerated` together with the
trivial-kernel theorem from the algebraic owner.  The final row only bundles those atomic results.
