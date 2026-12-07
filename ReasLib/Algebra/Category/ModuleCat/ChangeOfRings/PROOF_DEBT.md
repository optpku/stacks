# Proof Debt: ModuleCat Change of Rings

The non-`Prop` payloads in the restriction and quotient owners are explicit. Any `sorryAx` in an
axiom audit comes only from the proposition-valued compatibility, functoriality, or inverse-law
statements listed here.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Additive` | `ModuleCat.ExtendScalars.additive` | Prove that extension of scalars is additive on module morphisms. |
| `Additive` | `ModuleCat.ExtendScalars.preservesZeroMorphisms` | Prove that extension of scalars preserves zero morphisms. |
| `Restrict` | `submodule_smul_mem`, `mem_submodule_iff`, `range_submoduleSubtype`, `submodule_range`, `submodule_algebraMap` | Compute the restricted scalar action and identify carriers and ranges before and after restriction. |
| `Restrict` | `Surjective.map_smul`, `map_preimage`, `preimage_map` | Descend linearity along a surjective ring homomorphism and prove the two recovery identities. |
| `Restrict` | `isScalarTower`, `smulCommClass`, `baseSmulCommClass`, `compatibleSMul` | Record the canonical scalar-tower and commuting-action laws carried by restriction of scalars. |
| `Restrict` | `homComp_apply`, `identityIso_smul`, `identityIso_hom_apply`, `identityIso_inv_apply` | Compute the composition and identity comparisons on underlying elements. |
| `Quotient` | `quotientRel_iff`, `quotientCarrierEquiv_add`, `quotientCarrierEquiv_smul`, `quotientEquiv_mk`, `quotientEquiv_symm_mk` | Identify the two quotient relations for an arbitrary ring homomorphism, prove the carrier equivalence is linear, and compute it on representatives in both directions. |
| `Tensor` | `tensorIso_naturality`, `tensorLeftIso_naturality` | Prove naturality of the standard tensor model for extension of scalars and of its monoidal comparison. |
| `Tensor` | `restrictTensorIso_hom_tmul`, `restrictTensorIso_inv_tmul`, `restrictTensorIso_naturality` | Compute the restricted tensor comparison on pure tensors in both directions and prove its naturality. |
| `Tensor` | `ModuleCat.ExtendScalars.finite` | Transport finite generation across the explicit tensor comparison. |
| `Tensor` | `ModuleCat.ExtendScalars.free` | Transport freeness across the explicit tensor comparison. |
| `Tensor/HomologicalComplex` | `ModuleCat.ExtendScalars.restrictTensorComplexIso_app` | Identify each degree component of the complex comparison with the module-level restricted tensor comparison. |
| `Tensor/HomologicalComplex` | `ModuleCat.ExtendScalars.restrictTensorComplexIso_hom_naturality` | Prove naturality of the restricted tensor comparison on maps of homological complexes. |
| `Tensor/HomologicalComplex` | `ModuleCat.ExtendScalars.restrictTensorHomologyIso_hom_naturality` | Prove naturality of the induced restricted tensor comparison on homology. |

## Pushout Base Change

`Pushout.lean` constructs every component of the comparison from four explicit canonical tensor
isomorphisms.  No deferred field chooses a module map or an isomorphism.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Pushout` | `ModuleCat.Pushout.moduleIso_hom_naturality` | Verify that the four tensor-cancellation components commute with a module morphism; all complex and cochain comparisons are obtained functorially from this natural isomorphism. |

## Pullback Adjunctions

The surjective-pullback leaf keeps all three results proposition-valued.  The adjunction and its
unit/counit components are explicit data from `PullbackAdjunction.lean`; no new natural
transformation or module map is chosen here.

| Owner API | Design reason | Required mathematical content |
|---|---|---|
| `CategoryTheory.ModuleCat.Pullback.counit_isIso` | Records the fully-faithful side of the adjunction using the standard `IsIso` predicate rather than constructing a second inverse natural transformation. | Prove the counit of the canonical pullback adjunction is invertible for a surjective ring-pullback square. |
| `CategoryTheory.ModuleCat.Pullback.unit_app_surjective` | Places the reusable componentwise surjectivity theorem next to the adjunction; the namespace absorbs the construction, while `S` and `L` remain the only mathematical inputs. | Lift an arbitrary compatible pair in the fibre-product module to the source module. |
| `CategoryTheory.ModuleCat.Pullback.map_surjective` | Separates the general closure law for the right adjoint from the special unit calculation. | Show componentwise-surjective maps induce a surjective map on the fibre-product kernel. |

All three declarations in
`ReasLib/Algebra/Category/ModuleCat/ChangeOfRings/PullbackAdjunction/Surjective.lean` have body
exactly `:= sorry`.

## K-injective complexes

`KInjective.lean` keeps the generic exact-adjunction theorem in the neutral cochain-complex owner
and exposes only the three change-of-rings specializations that downstream algebra code repeatedly
needs.  All three declarations are propositions; the leaf introduces no functor, adjunction,
inverse, or complex as deferred data.

| Owner API | Design reason | Required mathematical content |
|---|---|---|
| `ModuleCat.RestrictScalars.isKInjective_of_flat` | The namespace records the operation being applied. Flatness stays an explicit hypothesis because it belongs to the chosen ring map, while K-injectivity remains an instance because it is the canonical object property consumed by the generic adjunction theorem. The commutative, same-universe boundary matches the canonical tensor-extension exactness owner used by this specialization. | Use `extendScalars f ⊣ restrictScalars f`, turn `f.Flat` into exactness of the left adjoint, and apply `CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint`. |
| `ModuleCat.CoextendScalars.isKInjective` | Coextension needs no flatness and works for arbitrary rings: its left adjoint is restriction of scalars, which is always exact. The short name is unambiguous inside the operation namespace. | Use `restrictScalars f ⊣ coextendScalars f`, exactness of restriction, and the same generic exact-adjunction theorem. |
| `ModuleCat.RestrictScalars.isKInjective_of_epi` | Reflection is separated from flat preservation because its mechanism is full faithfulness, not tensor exactness. The categorical `Epi` instance is retained so the canonical `RingHom.full_of_epi` instance can drive the adjunction unit; no inverse natural transformation is selected in the public API. The commutative-ring boundary comes from the `CommRingCat` epimorphism criterion. | Coextend the restricted complex, use the full-faithful unit of `restrictScalars f ⊣ coextendScalars f` to identify it with the original complex, and transport K-injectivity across that isomorphism. |

Every owner theorem above has body exactly `:= sorry` in
`ReasLib/Algebra/Category/ModuleCat/ChangeOfRings/KInjective.lean`.  These are the complete proof
units for tags 0915, 0917, and 0916 respectively; the adjunctions and change-of-rings functors they
reference are existing explicit data owners.
