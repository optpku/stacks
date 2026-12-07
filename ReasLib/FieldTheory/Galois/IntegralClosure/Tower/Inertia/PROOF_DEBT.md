# Proof debt: inertia in finite Galois towers

This manifest covers
`ReasLib/FieldTheory/Galois/IntegralClosure/Tower/Inertia.lean` for Stacks tag `0BU7`.
The subgroup homomorphisms are explicit restrictions or quotient maps; only their membership,
surjectivity, and cardinality properties remain deferred.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `integralClosure.Tower.restrict_mem_wildInertia` | `Ideal.mem_wildInertia_iff`, `restrict_mem_inertia`, and the square-ideal comparison in a finite flat DVR tower. | `:= sorry` |
| `integralClosure.Tower.wildInertiaHom_apply` | Unfold the explicit `MonoidHom.codRestrict` construction. | `:= sorry` |
| `integralClosure.Tower.wildInertia_le_comap_inertiaHom` | `restrict_mem_wildInertia` plus `inertiaHom_apply`. | `:= sorry` |
| `integralClosure.Tower.tameInertiaHom_mk` | `QuotientGroup.map_mk`. | `:= sorry` |
| `integralClosure.Tower.map_wildInertia_eq` | Lift through `inertiaHom_surjective`, then correct the cotangent action in the restriction kernel. | `:= sorry` |
| `integralClosure.Tower.wildInertiaHom_surjective` | Convert `map_wildInertia_eq` to surjectivity using `wildInertiaHom_apply`. | `:= sorry` |
| `integralClosure.Tower.tameInertiaHom_surjective` | `QuotientGroup.map_surjective_of_surjective`, `inertiaHom_surjective`, and quotient surjectivity. | `:= sorry` |
| `integralClosure.Tower.tameInertiaCard_dvd` | `MonoidHom.card_dvd_of_surjective` applied to `tameInertiaHom`. | `:= sorry` |
| `integralClosure.Tower.ramificationIdxIn_dvd` | The `Ideal.ramificationIdxIn_mul_ramificationIdxIn` tower formula. | `:= sorry` |

## Data audit

`wildInertiaHom` is `AlgEquiv.restrictNormalHom` restricted to the named wild inertia subgroups.
`tameInertiaHom` is the corresponding explicit `QuotientGroup.map`. Their carriers and maps do
not use `sorry`; any `sorryAx` reported by `#print axioms` is confined to Prop-valued subgroup
membership and normality fields inherited from the canonical owners.
