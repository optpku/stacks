# H1-regular quotient ideals: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.IsH1RegularIdeal.inf_sq_eq_mul` | Places the intersection identity under the regularity hypothesis that mathematically controls it. The quotient ideal is the canonical map of `J` into `A / I`, while `I <= J` remains explicit. |

The owner needs no Noetherian hypothesis or selected finite generators: those
are encapsulated by the local `IsH1RegularIdeal` predicate.

## Exact proof-unit manifest

The sole declaration in
`ReasLib/RingTheory/Ideal/Regularity/Quotient.lean` has body exactly
`:= sorry`:

1. `Ideal.IsH1RegularIdeal.inf_sq_eq_mul`
