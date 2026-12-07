# Proof debt: invariant ideal quotients

The public data `Ideal.Quotient.smulHom`, `actionHom`, `action`, `mkHom`, and `fixedPointsMap` is
given by explicit quotient maps, a monoid homomorphism, and an `Ideal.Quotient.lift`.  No quotient
action or ring map is selected by a `sorry` witness.  Pending axioms occur only in their containment,
action-law, lift-law, and injectivity proofs.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `Ideal.Quotient.le_comap_smul` | `:= sorry` | pending |
| `Ideal.Quotient.smulHom_mk` | `:= sorry` | pending |
| `Ideal.Quotient.smulHom_one` | `:= sorry` | pending |
| `Ideal.Quotient.smulHom_mul` | `:= sorry` | pending |
| `Ideal.Quotient.fixedPointsMap_zero` | `:= sorry` | pending |
| `Ideal.Quotient.fixedPointsMap_mk` | `:= sorry` | pending |
| `Ideal.Quotient.fixedPointsMap_comp_mk` | `:= sorry` | pending |
| `Ideal.Quotient.FixedPoints.map_ker` | `:= sorry` | pending |
| `Ideal.Quotient.FixedPoints.map_injective` | `:= sorry` | pending |

The quotient computation rows reduce to `Ideal.quotientMap_mk` and
`Ideal.Quotient.lift_mk`.  The kernel proof lifts a source quotient class, uses
`fixedPointsMap_mk`, and translates zero in `R ⧸ I` back to membership in `I`.
