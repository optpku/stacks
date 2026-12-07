# Ideal identity from an H1-regular quotient: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.inf_sq_eq_mul_of_quotient_generatedByH1RegularSequence` | Places the conclusion in the `Ideal` namespace and accepts the source's genuine existential finite generating family for `J.map (Ideal.Quotient.mk I)`. The witness does not escape the Prop conclusion, while `I <= J` and the exact quotient-generation equality remain explicit. |

No Noetherian or finite-generation class assumption is added; finite
generation is precisely the supplied witness.

## Exact proof-unit manifest

The sole declaration in
`ReasLib/RingTheory/Sequence/Koszul/Regularity/Ideal.lean` has body exactly
`:= sorry`:

1. `Ideal.inf_sq_eq_mul_of_quotient_generatedByH1RegularSequence`

