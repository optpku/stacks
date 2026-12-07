# Proof Debt: Ext Base Change for Ideal-Power Torsion Modules

The direct base-change map and canonical torsion cover are explicit data owned by
`FlatBaseChange.map` and `ModuleCat.IdealPower.Cover`. This leaf contains only the four
Prop-valued reduction steps below and introduces no choices.

| Proof unit | Required mathematical content |
|---|---|
| `CategoryTheory.ModuleCat.Ext.IdealPower.BaseChange.cover_map_bijective` | Apply `IdealQuotient.BaseChange.map_bijective_pow` componentwise and then `FlatBaseChange.map_coproduct_bijective` to the positive-power quotient cover. |
| `CategoryTheory.ModuleCat.Ext.IdealPower.BaseChange.map_injective` | Descend injectivity from the canonical epi cover using `FlatBaseChange.map_injective_of_epi` and the 05EC Hom bijections for the cover and its kernel. |
| `CategoryTheory.ModuleCat.Ext.IdealPower.BaseChange.map_surjective` | Descend surjectivity from the canonical epi cover using `FlatBaseChange.map_surjective_of_epi`; obtain kernel injectivity from `map_injective` and `Cover.kernel_torsion`. |
| `CategoryTheory.ModuleCat.Ext.IdealPower.BaseChange.map_bijective` | Combine `map_injective` and `map_surjective`. |
