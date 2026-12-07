# Artinian quotients of henselizations: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.quotientPowMap_bijective` | Exposes the canonical quotient map and its exact property without selecting an inverse from deferred bijectivity. |
| `IsStrictHenselizationOf.quotientPowAlgebra` | Names the canonical algebra structure induced at each maximal-ideal-power quotient; the stage `n` is explicit because these structures must not become competing global instances. |
| `IsStrictHenselizationOf.exists_quotientPow_basis_lifts` | Keeps the simultaneous choice of lifts and bases inside an existential proposition, so no basis selected by `sorry` enters the data API. |
| `IsStrictHenselizationOf.map_baseMaximalIdeal_eq_map_henselizationMaximalIdeal` | Records the ideal equality needed to compare the direct and two-step scalar towers, while leaving the intermediate henselization explicit. |

`quotientPowAlgebra` is the only concrete datum introduced here. It is built
directly with `Ideal.Quotient.algebraQuotientOfLEComap`; it does not use the
bijectivity theorem to choose an inverse. The `letI` in the basis theorem is
confined to one quotient stage and installs precisely this named structure.

The `#print axioms` audit reports `sorryAx` for `quotientPowAlgebra`. Its source
is the deferred proposition
`RingHom.IsLocalHom.pow_maximalIdeal_le_comap` supplied as the well-definedness
certificate to the canonical quotient construction. Thus the dependency is
confined to a proof field of the quotient map: the carrier operations and ring
homomorphism are explicit, and no element, basis, or inverse is selected by the
deferred proof.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Henselian/ArtinianQuotient.lean` have bodies exactly
`:= sorry`:

1. `IsHenselizationOf.quotientPowMap_bijective`
2. `IsStrictHenselizationOf.exists_quotientPow_basis_lifts`
3. `IsStrictHenselizationOf.map_baseMaximalIdeal_eq_map_henselizationMaximalIdeal`

`IsStrictHenselizationOf.quotientPowAlgebra` is audited separately with
`#print axioms` because it is concrete data, not a proof unit.
