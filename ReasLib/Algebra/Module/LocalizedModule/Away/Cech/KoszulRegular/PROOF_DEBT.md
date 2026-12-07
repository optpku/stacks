# Cech cohomology for Koszul-regular families: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.isZero_of_isKoszulRegularSequence` | States the exact source conclusion on the canonical extended alternating Cech complex: every cohomological degree other than the family length is zero. The finite family and exceptional top degree remain explicit, and no Noetherian or local-ring assumption is added. |

The theorem consumes the neutral finite-family Koszul-regularity predicate and
the existing Cech/Koszul comparison owner. It does not construct another Cech
complex, powered Koszul system, or reindexing datum.

## Exact proof-unit manifest

The sole declaration in
`ReasLib/Algebra/Module/LocalizedModule/Away/Cech/KoszulRegular.lean` has body
exactly `:= sorry`:

1. `LocalizedModule.Away.Cech.Alternating.Cohomology.isZero_of_isKoszulRegularSequence`
