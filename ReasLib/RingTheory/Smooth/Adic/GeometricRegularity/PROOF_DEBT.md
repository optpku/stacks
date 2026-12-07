# Geometric regularity and adic smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `regularLocalRing_iff_formallySmooth_for_maximalIdeal_adic_of_charZero` | Gives the characteristic-zero criterion as a direct equivalence, where residue extensions are automatically separable. |
| `geometricallyRegular_formallySmooth_for_maximalIdeal_adic_tfae_of_charP` | Keeps the five positive-characteristic criteria symmetric through `List.TFAE`. |

The positive-characteristic theorem includes geometric regularity, adic formal
smoothness, regularity after finite subextensions of the one-`p`th-root field,
and two cotangent injectivity tests. `List.TFAE` is appropriate because no one
criterion is the canonical root of the other four.

The induced `CharP A p`, the two canonical `ZMod p` algebra structures, and
their scalar tower are installed only inside the theorem type. These are defeq
and instance-diamond pins needed to form the comparison maps; they do not
become extra caller-selected public data.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/Smooth/Adic/GeometricRegularity.lean` have bodies exactly
`:= sorry`:

1. `regularLocalRing_iff_formallySmooth_for_maximalIdeal_adic_of_charZero`
2. `geometricallyRegular_formallySmooth_for_maximalIdeal_adic_tfae_of_charP`
