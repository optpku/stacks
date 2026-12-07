# Faithfully-flat descent of H1-regular ideals: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.IsH1RegularIdeal.of_faithfullyFlat` | States descent at the exact degree-one regularity level, using a ring homomorphism and its mapped ideal rather than ambient algebra instances. |

Keeping this theorem separate from Koszul and quasi-regular descent preserves
the weakest hypothesis available to each consumer.

## Exact proof-unit manifest

The sole declaration in
`ReasLib/RingTheory/Ideal/Regularity/FaithfullyFlat.lean` has body exactly
`:= sorry`:

1. `Ideal.IsH1RegularIdeal.of_faithfullyFlat`
