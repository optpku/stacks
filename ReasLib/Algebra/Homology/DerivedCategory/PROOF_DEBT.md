# Proof Debt: K-Injective and K-Projective Transport

The leaves `KInjective.lean` and `KProjective.lean` own only
proposition-valued transport and homotopy-uniqueness statements. Their bounded
specializations add no chosen resolutions or derived-category data. A chosen
`HasDerivedCategory` appears only in the map-bijection statements whose target
mentions `DerivedCategory.Qh`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/KInjective` | `IsKInjective.precomp_bijective_of_quasiIso`, `IsKInjective.homotopic_lifts_of_quasiIso` | A quasi-isomorphism is invertible after deriving, and the K-injective homotopy-to-derived comparison transports that inverse back to homotopy classes. |
| `DerivedCategory/KInjective/Bounded` | bounded injective specializations and `InjectivePlus.toDerived_map_bijective` | Use the canonical K-injective instance on a bounded-below termwise-injective complex. |
| `DerivedCategory/KProjective` | `IsKProjective.postcomp_bijective_of_quasiIso`, `IsKProjective.homotopic_lifts_of_quasiIso` | The dual transport through the K-projective homotopy-to-derived comparison. |
| `DerivedCategory/KProjective/Bounded` | bounded projective specializations and `ProjectiveMinus.toDerived_map_bijective` | Use the canonical K-projective instance on a bounded-above termwise-projective complex. |
| `DerivedCategory/KProjective/Vanishing` | generic support-separated Hom vanishing and its adjacent-bound specializations | Use K-projectivity to compute maps in the homotopy and derived categories, then apply the cohomological support bounds. |
| `DerivedCategory/KProjective/Lift` | `IsKProjective.existsHomotopyLift`, `ProjectiveMinus.existsHomotopyLift` | Apply the mapping-cone vanishing bridge and exactness of represented Hom on the distinguished mapping-cone triangle. |
| `DerivedCategory/ProjectiveModel` | `DerivedCategory.IsLE.exists_projective_model` | Choose a representative of the bounded-above derived object and apply the projective-resolution existence theorem to obtain a `ProjectiveMinus` model, with its comparison exposed as `IsIsomorphic`. |

## Good Lower Truncations

The truncation leaf packages the derived comparison without choosing a new representative.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Truncation` | `DerivedCategory.Q.isIso_map_πTruncGE`, `DerivedCategory.Q.truncGEIso_hom` | Recognize the canonical projection as a quasi-isomorphism from the cohomological lower-bound hypothesis and expose the forward map of the resulting canonical isomorphism. |

## Sequential Module Tensor

`TensorProduct/Sequential.lean` contributes only proposition-valued module
specializations of the generic derived tensor and sequential-derived-limit
interfaces; it introduces no chosen complex, functor, or representative.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/TensorProduct/Sequential` | `SequentialModule.hasDerivedTensor` | Construct the fixed-left and fixed-right total left derived tensor functors for pointwise tensoring on sequential module systems. |
| `DerivedCategory/TensorProduct/Sequential` | `SequentialModule.tensorLeftFactor` | Compare fixed-left tensoring by a derived constant module with stagewise derived evaluation, then invoke the generic `Pro.SequentialHom.isIso_toHom_whiskerRight` transport law. |

## Derived Tensor Owners

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/ModuleCat/Tensor` | `ModuleCat.hasDerivedTensor`, `ModuleCat.hasDerivedTensorBifunctor` | Replace the module-level proposition placeholders by a canonical K-flat resolution/model owner when a functorial module resolution is available; until then these remain existence inputs and must not be treated as a proof of a `Qh` monoidal comparison. |
| `DerivedCategory/ModuleCat/Tensor` | `ModuleCat.derivedTensorBifunctorRightCompatible` | Record the extra proposition-valued compatibility gate needed after fixing the right variable of the two-variable module tensor. Its proof remains deferred; it is intentionally not promoted to a `Qh` monoidal instance. |
| `DerivedCategory/TensorProduct` | `tensorRightFunctorSourceIso`, `tensorRightFunctor_hasLeftDerivedFunctor` | Use the source comparison to transport left-derived existence; the instance now requires `DerivedTensor.Right.Has`, so homotopy monoidality alone cannot create a derived functor. |
| `DerivedCategory/TensorProduct` | `DerivedTensorProduct.bifunctorIso`, `DerivedTensorProduct.objIsoBifunctor`, `DerivedTensorProduct.comm`, `CategoryTheory.derivedTensorProduct_comm` | Thin module-specific bridges to the generic two-variable/fixed-right owners. Symmetry is transported through the true bifunctor comparison; no unconditional ambient tensor comparison is exported. |
| `CategoryTheory/DerivedCategory/Monoidal/Tensor/Bifunctor/Unit` | `DerivedTensor.Bifunctor.Monoidal.Unit.pair`, `ambientComponent`, `ambientIso`, `functorIsoOfModels`, `objIsoOfModels`, `leftUnitObjIso`, `functorIso`, `objIso`, their forward/inverse naturality and component formulas, and their fixed-right agreement laws | Fix the first tensor variable at an arbitrary `U` equipped with an explicit `U ≅ 𝟙_`. The ambient comparison and its naturality require only the monoidal structure on the derived category. The functor-level model comparison additionally consumes the parent `IsNatural` certificate; pointwise fixed-right compatibility alone is not promoted to a NatIso. Explicit-model and canonical-bifunctor layers are separate, and all Unit-level naturality and agreement laws are proved from the supplied certificate. No monoidal structure, unit object, or coherence proof is inferred. The owner is category-polymorphic. |
| `CategoryTheory/DerivedCategory/Monoidal/Tensor/Right/Associativity` | `DerivedTensor.Right.tensorAssoc`, `assoc`, `assoc_hom_naturality`, `assoc_inv_naturality`, and the forward/inverse middle and right naturality laws | Construct the three-factor fixed-right derived tensor comparison from one explicit `Right.Monoidal.Model`. The owner is category-polymorphic and retains independent category, morphism, and derived-category universes. Its data is a concrete composite of supplied model isomorphisms and the ambient tensor associator; all naturality obligations remain proposition-valued. No global derived monoidal instance or implicit model family is installed. |
| `CategoryTheory/DerivedCategory/Monoidal/Tensor/Right/Closed/Currying` | `DerivedTensor.Right.Closed.Currying.compositeAdjunctionOf`, `comparisonAdjunctionOf`, `natIsoOf`, `isoOf`, their right-adjoint/mate/specification/component laws, and forward/inverse left, middle, and target naturality | Own the functor-level currying comparison for any explicit closed structure and fixed-right tensor model. `natIsoOf` is the concrete right-adjoint uniqueness comparison; `isoOf` reuses the established tensor-source object isomorphism, and `natIsoOf_app` is the agreement theorem between those two levels. The construction is category-polymorphic and introduces no RHom, ModuleCat, or local-instance dependency. |

## Pseudo-Coherent Tensor Products

`PseudoCoherent/Tensor.lean` contains only closure properties of the explicit pseudo-coherence
predicates and introduces no representative, tensor product, or comparison data.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/PseudoCoherent/Tensor` | `DerivedCategory.IsMPseudoCoherent.tensor` | Tensor bounded finite-free approximations and use the standard t-structure upper bounds to obtain the cutoff `max (m + a) (n + b)`. |
| `DerivedCategory/PseudoCoherent/Tensor` | `DerivedCategory.IsPseudoCoherent.tensor` | Choose upper bounds for the two pseudo-coherent objects and apply the bounded tensor theorem in every pseudo-coherence degree. |

## Injective-Amplitude Compatibility

`InjectiveAmplitude.lean` is the module-category compatibility leaf for the generic
`CategoryTheory.DerivedCategory` owner.  Its two abbreviations are definitionally transparent;
only the unbundled representative and existential-interval views are deferred propositions.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/InjectiveAmplitude` | `hasInjectiveAmplitudeIn_iff_exists_representative`, `hasFiniteInjectiveDimension_iff` | Unpack the generic bundled representative and the indexed-union definition at the `ModuleCat` specialization. |
| `DerivedCategory/InjectiveAmplitude/Ext` | `iff_idealQuotient_ext_subsingleton`, `ext_tfae` | Use the regular module, projective detection of cohomology, and the ideal-quotient Baer criterion to reduce the generic all-module Ext condition to quotients `R ⧸ I`. |
| `DerivedCategory/InjectiveAmplitude/Noetherian` | `HasFiniteInjectiveDimension.iff_eventually_idealQuotient_ext` | Apply Noetherian induction on prime quotients, finite-module devissage, finiteness of derived Ext, and Nakayama's lemma for an ideal contained in the Jacobson radical. |
| `DerivedCategory/InjectiveAmplitude/Local` | `HasFiniteInjectiveDimension.iff_eventually_residueField_ext` | Specialize the Noetherian ideal-quotient criterion to the maximal ideal and identify its quotient with `IsLocalRing.ResidueField R`. |

## Perfectness Under Scalar Change

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Perfect/Extension` | `DerivedCategory.IsPerfect.extension` | Show that termwise scalar extension of a bounded finite-projective representative computes derived extension and remains bounded finite-projective. |
| `Perfect/Restriction` | `DerivedCategory.IsPerfect.restrictScalars` | Combine pseudo-coherence and finite Tor-dimension transport through exact restriction of scalars when the target module is perfect over the source. |
| `Perfect/ModuleExtension` | `ModuleCat.IsPerfect.extendScalars` | Use flatness to identify ordinary scalar extension of a degree-zero perfect module with the corresponding derived extension and preserve finite-projective boundedness. |
| `Perfect/Tensor` | `DerivedCategory.IsPerfect.tensor` | Tensor bounded finite-projective representatives and transport the result through the fixed-right derived tensor functor. |
| `Perfect/FaithfullyFlat` | `DerivedCategory.IsPerfect.of_faithfullyFlat`, `extension_iff_of_faithfullyFlat` | Descend pseudo-coherence and finite Tor dimension through a faithfully flat derived extension, then recover perfectness. |
| `Perfect/LocalizationAway` | `DerivedCategory.IsPerfect.of_localizationAway_unitIdeal` | Glue pseudo-coherence and finite Tor dimension from a finite principal-localization cover generating the unit ideal. |
