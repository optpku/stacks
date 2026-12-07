# Proof debt: normalization after DVR base change

This leaf owns the tensor comparison map and the finite, Henselian, separable, purely inseparable,
and Nagata consequences collected in Remark 15.115.1.  Product decompositions remain existential;
the API never chooses or orders the generic-fiber branches globally.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `integralClosure.BaseChange.tensorMap_tmul` | Computation rule for the explicit tensor comparison. | `:= sorry` equality |
| `integralClosure.BaseChange.factorMap_apply` | Computation rule after selecting one reduced-tensor factor. | `:= sorry` equality |
| `DVR.BaseChange.branchMap_apply` | Computation rule for the maximal-factor comparison map. | `:= sorry` equality |
| `DVR.BaseChange.tensorMap_isIntegral` | Integrality of the normalization comparison. | `:= sorry` proposition |
| `DVR.BaseChange.tensorMap_kernel_isLocallyNilpotent` | Exact elementwise nilpotence assertion from the source remark. | `:= sorry` proposition |
| `DVR.BaseChange.tensorMap_kernel_isNilpotent` | Finite-source strengthening from local nilpotence to ideal nilpotence. | `:= sorry` proposition |
| `DVR.BaseChange.sourceIsDedekindDomain` | Dedekind structure on the source normalization. | `:= sorry` proposition |
| `DVR.BaseChange.sourceModuleFinite_of_finiteSeparable` | Source finiteness in the finite separable case. | `:= sorry` proposition |
| `DVR.BaseChange.sourceModuleFinite_of_nagata` | Source finiteness under the Nagata hypothesis. | `:= sorry` proposition |
| `DVR.BaseChange.sourceIsDVR_of_finitePurelyInseparable` | Source DVR witnesses after purely inseparable base change. | `:= sorry` existential proposition |
| `DVR.BaseChange.targetIsDedekindRing` | Dedekind-ring structure on the potentially disconnected target normalization. | `:= sorry` proposition |
| `DVR.BaseChange.targetFiniteProductOfDedekindDomains` | Symmetric finite product description of the target normalization. | `:= sorry` existential proposition |
| `DVR.BaseChange.targetLocalizationIsDVR` | Domain and DVR witnesses for a selected target branch. | `:= sorry` existential proposition |
| `DVR.BaseChange.targetModuleFinite_of_finiteSeparable` | Target finiteness in the finite separable case. | `:= sorry` proposition |
| `DVR.BaseChange.targetModuleFinite_of_nagata` | Target finiteness under the Nagata hypothesis. | `:= sorry` proposition |
| `DVR.BaseChange.targetIsDVR_of_finitePurelyInseparable` | Target DVR witnesses after purely inseparable base change. | `:= sorry` existential proposition |
| `DVR.BaseChange.sourceIsDVR_of_henselian` | Collapse of the source normalization to one Henselian DVR branch. | `:= sorry` proposition |
| `DVR.BaseChange.targetExistsUnique_of_henselian` | Existence and uniqueness of a target branch over a source branch. | `:= sorry` existential proposition |

## Proof-unit manifest

All eighteen deferred declarations above are in
`ReasLib/RingTheory/DiscreteValuationRing/Extension/BaseChange/Normalization.lean`.  Each is one
independent proof unit and has an immediately following `Proof strategy:` comment.

`tensorMap_kernel_isLocallyNilpotent` is the literal source property.  The stronger
`tensorMap_kernel_isNilpotent` deliberately includes `FiniteDimensional K K1`: without finite
generation, elementwise nilpotence need not imply that one power of the whole kernel vanishes.

## Data audit

`integralClosure.BaseChange.tensorMap` is the explicit composite of the tensor commutativity
equivalence and `IsScalarTower.toAlgHom.liftEquiv`.  `factorMap` is its explicit composite with
`Algebra.TensorProduct.includeRight`; `DVR.BaseChange.branchMap` specializes that same map to the
canonical quotient field of a selected maximal factor.  No carrier, factor, branch, ring map, or
algebra map is selected by `sorry`.  Deferred obligations are computation equalities, algebraic
properties, proposition-valued instances, or source-authentic existence statements.

The owner-level `#print axioms` output for these maps can contain `sorryAx` through the inherited
proof that the ambient comparison lands in the relevant integral-closure subtype.  That dependency
is confined to a Prop-valued membership field; the tensor formula, quotient carrier, branch index,
and underlying ring-homomorphism expressions are all explicit.
