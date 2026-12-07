# Faithfully-flat descent of quasi-regular ideals: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.IsQuasiRegularIdeal.of_faithfullyFlat` | Owns descent at the weakest ideal regularity level, formulated on the exact mapped ideal under a faithfully flat ring homomorphism. |

The map-level statement avoids local scalar-action pins and can be specialized
to any canonical algebra map by downstream code.

## Exact proof-unit manifest

The sole declaration in
`ReasLib/RingTheory/Ideal/QuasiRegular/FaithfullyFlat.lean` has body exactly
`:= sorry`:

1. `Ideal.IsQuasiRegularIdeal.of_faithfullyFlat`
