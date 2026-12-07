# Cotangent modules of quasi-regular ideals: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.IsQuasiRegularIdeal.cotangent_finiteProjective` | States the source conclusion on the canonical conormal module `I.Cotangent` and packages finiteness plus projectivity in the existing `Module.FiniteProjective` predicate. |

The scalar ring is canonically `R / I`; no alternate quotient module or chosen
basis is introduced.

## Exact proof-unit manifest

The sole declaration in
`ReasLib/RingTheory/Ideal/QuasiRegular/Cotangent.lean` has body exactly
`:= sorry`:

1. `Ideal.IsQuasiRegularIdeal.cotangent_finiteProjective`
