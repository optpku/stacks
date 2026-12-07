# Koszul-regular ideals: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.IsKoszulRegularIdeal` | Defines the ideal property through the shared principal-open finite-generation owner and the neutral finite-family Koszul-regularity predicate. |
| `Ideal.isKoszulRegularIdeal_iff` | Expands the generic local-generation predicate into the prime-neighborhood criterion used by geometric consumers. |
| `Ideal.IsKoszulRegularIdeal.fg` | Exposes global finite generation as a direct consequence so clients need not replay quasi-compactness of the prime spectrum. |

All declarations are Prop-valued. The local generator family remains under an
existential because the source ideal condition is itself an existence
property; no generator family is exposed as canonical data.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/Ideal/KoszulRegular.lean` have bodies exactly `:= sorry`:

1. `Ideal.isKoszulRegularIdeal_iff`
2. `Ideal.IsKoszulRegularIdeal.fg`
