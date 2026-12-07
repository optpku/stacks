# Koszul algebra functoriality: API design and proof debt

This leaf upgrades a compatible linear map to a morphism of commutative
Koszul algebra objects and exposes the associated restriction bimodule.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `KoszulComplex.map_one` | Isolates preservation of the exterior unit, one of the two laws needed to bundle the algebra map. | `:= sorry`. |
| `KoszulComplex.map_mul` | Isolates preservation of exterior multiplication. | `:= sorry`. |
| `KoszulComplex.commMonMap` | Bundles the already-owned Koszul chain map with the two explicit multiplicative laws; no new component maps are chosen. | Explicit data with Prop law fields. |
| `KoszulComplex.commMonMap_hom` | States that forgetting multiplication recovers the canonical chain map. | `:= sorry`. |
| `KoszulComplex.commMonMap_hom_f` | Exposes the degreewise exterior-power component used in calculations. | `:= sorry`. |
| `KoszulComplex.commMonMap_id` | Supplies identity functoriality at the bundled algebra level. | `:= sorry`. |
| `KoszulComplex.commMonMap_comp` | Supplies composition functoriality without introducing a separate functor wrapper. | `:= sorry`. |
| `KoszulComplex.leftAction` | Defines restriction of the target regular action explicitly as map-then-multiply. | Explicit data. |
| `KoszulComplex.restrictionBimodule` | Reuses the canonical right-extension bimodule owner rather than duplicating module actions. | Explicit data view. |
| `KoszulComplex.restrictionBimodule_X` | Records that restriction changes the action, not the target complex. | `:= sorry`. |
| `KoszulComplex.restrictionBimodule_actLeft` | Identifies the bundled action with the explicit `leftAction` formula. | `:= sorry`. |

Compatibility `phi'.comp psi = phi` is an explicit proposition because it is
specific to the chosen map.  It is not a typeclass.  The single-universe
surface follows the monoidal `ModuleCat R` owner used to package algebra
objects and bimodules.

## Concrete-data audit

The underlying chain map of `commMonMap` is explicitly `map psi hpsi`;
`sorryAx` occurs only in its unit and multiplication laws and inherited chain
map compatibility.  `leftAction` is an explicit composite.
`restrictionBimodule` reuses the canonical right-extension construction.  No
inverse or action is selected from an existential theorem.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Sequence/Koszul/Functoriality.lean` have bodies exactly
`:= sorry`:

1. `KoszulComplex.map_one`
2. `KoszulComplex.map_mul`
3. `KoszulComplex.commMonMap_hom`
4. `KoszulComplex.commMonMap_hom_f`
5. `KoszulComplex.commMonMap_id`
6. `KoszulComplex.commMonMap_comp`
7. `KoszulComplex.restrictionBimodule_X`
8. `KoszulComplex.restrictionBimodule_actLeft`

`commMonMap`, `leftAction`, and `restrictionBimodule` are concrete data owners.
