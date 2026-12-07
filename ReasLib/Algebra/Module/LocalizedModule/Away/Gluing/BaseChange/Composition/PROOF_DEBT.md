# Proof debt: gluing base-change composition

The concrete local comparison is a composite of
`PreGluing.baseChangeLocalModuleIso`, `ModuleCat.extendScalarsComp`, and the
composition law for `Localization.awayMap`.  The forward and inverse gluing
morphisms use those explicit local maps, and the final object and natural
isomorphisms use those explicit morphisms.

The following proposition-valued declarations remain proof units:

1. `LocalizedModule.Away.Gluing.baseChangeCompHom_comm`
2. `LocalizedModule.Away.Gluing.baseChangeCompInv_comm`
3. `LocalizedModule.Away.Gluing.baseChangeComp_hom_inv_id`
4. `LocalizedModule.Away.Gluing.baseChangeComp_inv_hom_id`
5. `LocalizedModule.Away.Gluing.baseChangeComp_naturality`

None of these proof units supplies a carrier, local map, overlap map, inverse,
or component of the natural isomorphism.
