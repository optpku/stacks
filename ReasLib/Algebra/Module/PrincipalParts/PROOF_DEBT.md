# Principal-parts proof debt

This manifest lists every direct `sorry` in the algebraic
`ReasLib.Algebra.Module.PrincipalParts` module tree. Each line is one proof
unit. Structure fields are listed separately when a declaration contains more
than one placeholder. The carrier types and maps are explicit; the placeholders
below discharge proposition-valued laws.

## BaseChange (10)

- `PrincipalParts.BaseChange.Internal.isScalarTowerToTarget`
- `PrincipalParts.BaseChange.Internal.isScalarTowerToIntermediateTarget`
- `PrincipalParts.BaseChange.Internal.sourceMap.map_smul'`
- `PrincipalParts.BaseChange.Internal.operatorMem`
- `PrincipalParts.BaseChange.Internal.mapFun_add`
- `PrincipalParts.BaseChange.Internal.mapFun_smul`
- `PrincipalParts.BaseChange.moduleMap_apply`
- `PrincipalParts.BaseChange.map_apply_universalDifferential`
- `PrincipalParts.BaseChange.map_id`
- `PrincipalParts.BaseChange.map_comp`

## Basic (1)

- `PrincipalParts.representingEquiv_natural`

## Diagonal (10)

- `PrincipalParts.Diagonal.quotientClass.map_add'`
- `PrincipalParts.Diagonal.quotientClass.map_smul'`
- `PrincipalParts.Diagonal.quotientClass.isDifferentialOperatorOfOrder`
- `PrincipalParts.Diagonal.toQuotient.apply_universalDifferential`
- `PrincipalParts.Diagonal.relation_le_ker`
- `PrincipalParts.Diagonal.toQuotient.comp_fromQuotient`
- `PrincipalParts.Diagonal.fromQuotient.comp_toQuotient`
- `PrincipalParts.Diagonal.equiv_apply`
- `PrincipalParts.Diagonal.equiv_symm_apply`
- `PrincipalParts.Diagonal.equiv.apply_universalDifferential`

## FirstOrder (19)

- `PrincipalParts.FirstOrder.id_isDifferentialOperatorOfOrder`
- `PrincipalParts.FirstOrder.projection_apply_universalClass`
- `PrincipalParts.FirstOrder.derivationLinear.map_add'`
- `PrincipalParts.FirstOrder.derivationLinear.map_smul'`
- `PrincipalParts.FirstOrder.derivation.leibniz'`
- `PrincipalParts.FirstOrder.cotangentComponent_D`
- `PrincipalParts.FirstOrder.cotangentLinear.map_add'`
- `PrincipalParts.FirstOrder.cotangentLinear.map_smul'`
- `PrincipalParts.FirstOrder.cotangentTo_tmul`
- `PrincipalParts.FirstOrder.cotangentTo_D_tmul`
- `PrincipalParts.FirstOrder.projection_comp_cotangentTo`
- `PrincipalParts.FirstOrder.exact`
- `PrincipalParts.FirstOrder.cotangentTo_injective`
- `PrincipalParts.FirstOrder.projection_surjective`
- `PrincipalParts.FirstOrder.shortExact`
- `PrincipalParts.FirstOrder.projection_naturality`
- `PrincipalParts.FirstOrder.cotangentTo_naturality`
- `PrincipalParts.FirstOrder.sequenceMap.comm₁₂`
- `PrincipalParts.FirstOrder.sequenceMap.comm₂₃`

## FirstOrder.Decomposition (5)

- `PrincipalParts.FirstOrder.toCotangentProd_comp_from`
- `PrincipalParts.FirstOrder.fromCotangentProd_comp_to`
- `PrincipalParts.FirstOrder.equivCotangentProd_apply`
- `PrincipalParts.FirstOrder.equivCotangentProd_symm_apply`
- `PrincipalParts.FirstOrder.representingEquivCotangentProd_natural`

## FirstOrder.Truncation (1)

- `PrincipalParts.FirstOrder.projection_eq_truncate`

## FormallyEtale (2)

- `PrincipalParts.BaseChange.FormallyEtale.isBaseChange`
- `PrincipalParts.BaseChange.FormallyEtale.equiv_toLinearMap`

## Functorial (4)

- `PrincipalParts.map_mem`
- `PrincipalParts.map_apply_universalDifferential`
- `PrincipalParts.map_id`
- `PrincipalParts.map_comp`

## RingHom (7)

- `PrincipalParts.RingHom.representingEquiv_natural`
- `PrincipalParts.RingHom.representingModuleIso_naturality`
- `PrincipalParts.RingHom.map_universalClass`
- `PrincipalParts.RingHom.map_id`
- `PrincipalParts.RingHom.map_comp`
- `PrincipalParts.RingHom.functor.additive`
- `PrincipalParts.RingHom.functor.linear`

## RingHom.BaseChange (5)

- `PrincipalParts.RingHom.BaseChange.map_universalClass`
- `PrincipalParts.RingHom.BaseChange.idSquare`
- `PrincipalParts.RingHom.BaseChange.map_id`
- `PrincipalParts.RingHom.BaseChange.compSquare`
- `PrincipalParts.RingHom.BaseChange.map_comp`

## RingHom.BaseChange.Truncation (1)

- `PrincipalParts.RingHom.BaseChange.map_truncate`

## RingHom.FirstOrder (8)

- `PrincipalParts.RingHom.FirstOrder.zero`
- `PrincipalParts.RingHom.FirstOrder.cotangentMap_id`
- `PrincipalParts.RingHom.FirstOrder.cotangentMap_comp`
- `PrincipalParts.RingHom.FirstOrder.cotangentTo_naturality`
- `PrincipalParts.RingHom.FirstOrder.projection_naturality`
- `PrincipalParts.RingHom.FirstOrder.sequenceMap_id`
- `PrincipalParts.RingHom.FirstOrder.sequenceMap_comp`
- `PrincipalParts.RingHom.FirstOrder.shortExact`

## RingHom.Truncation (5)

- `PrincipalParts.RingHom.truncate_universalClass`
- `PrincipalParts.RingHom.truncate_surjective`
- `PrincipalParts.RingHom.truncate_refl`
- `PrincipalParts.RingHom.truncate_trans`
- `PrincipalParts.RingHom.truncate_naturality`

## RingHom.ZerothOrder (4)

- `PrincipalParts.RingHom.ZerothOrder.projection_inclusion`
- `PrincipalParts.RingHom.ZerothOrder.inclusion_projection`
- `PrincipalParts.RingHom.ZerothOrder.projection_naturality`
- `PrincipalParts.RingHom.ZerothOrder.inclusion_naturality`

## TensorProduct (2)

- `PrincipalParts.BaseChange.TensorProduct.isBaseChange`
- `PrincipalParts.BaseChange.TensorProduct.lift_bijective`

## Truncation (7)

- `PrincipalParts.universalDifferential_mono`
- `PrincipalParts.truncate_apply_universalDifferential`
- `PrincipalParts.truncate_refl`
- `PrincipalParts.truncate_trans`
- `PrincipalParts.truncate_surjective`
- `PrincipalParts.truncate_naturality`
- `PrincipalParts.truncate_baseChange`

## ZerothOrder (7)

- `PrincipalParts.ZerothOrder.id_isDifferentialOperatorOfOrder`
- `PrincipalParts.ZerothOrder.universalDifferential_smul`
- `PrincipalParts.ZerothOrder.projection_apply_universalDifferential`
- `PrincipalParts.ZerothOrder.projection_comp_inclusion`
- `PrincipalParts.ZerothOrder.inclusion_comp_projection`
- `PrincipalParts.ZerothOrder.projection_naturality`
- `PrincipalParts.ZerothOrder.inclusion_naturality`
