# Adic formal smoothness and regularity: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `isRegularLocalRing_of_formallySmooth_for_maximalIdeal_adic` | States the regularity conclusion directly; Noetherianity is needed only in this forward criterion. |
| `formallySmooth_for_maximalIdeal_adic_of_isRegularLocalRing_of_isSeparableOver` | Separates the converse and records residue-field separability as its exact additional hypothesis. |

The two directions are deliberately separate rather than packaged as an
unconditional equivalence: formal smoothness implies regularity for a
Noetherian local algebra, while regularity implies formal smoothness only after
the residue-field extension is known to be separable. The maximal ideal is
canonical from `IsLocalRing`, so it is not repeated as a caller-supplied ideal.

Both conclusions are Prop-valued and install no new local-ring, regularity, or
separability instance.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/Smooth/Adic/Regularity.lean` have bodies exactly `:= sorry`:

1. `isRegularLocalRing_of_formallySmooth_for_maximalIdeal_adic`
2. `formallySmooth_for_maximalIdeal_adic_of_isRegularLocalRing_of_isSeparableOver`
