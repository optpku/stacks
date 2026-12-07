# Proof Debt: Bounded-Below Injective Derived Equivalence

## Injective Amplitude

The predicates in `InjectiveAmplitude.lean` are explicit object properties.  Their witnesses are
supplied bundled complexes; no declaration chooses a representative.  All deferred work below is
proposition-valued closure, comparison, or existence mathematics.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/InjectiveAmplitude` | representative characterizations, interval monotonicity, isomorphism closure, t-structure bounds, and finite-dimension closure | Unpack a bounded injective representative, transport it through cochain or derived isomorphisms, and compare the indexed supremum with existence of one interval. |
| `DerivedCategory/InjectiveAmplitude/Shift` | the two shift equivalences and shift-stability instance | Shift the representative complex and translate both strict support bounds by the cohomological shift. |
| `DerivedCategory/InjectiveAmplitude/Single` | the three single-object bounds | Choose a bounded injective resolution supplied by finite categorical injective dimension and place it at the requested cohomological degree. |
| `DerivedCategory/InjectiveAmplitude/Triangulated` | the three distinguished-triangle bounds, zero/extension closure, and triangulated-property instance | Strictify a morphism between bounded K-injective representatives and use its mapping cone, tracking the endpoint shift at each rotated vertex. |
| `DerivedCategory/InjectiveAmplitude/Retracts` | fixed-interval and finite-dimension retract closure | Lift the derived idempotent to the bounded homotopy category of injectives using K-injectivity, split it there, and transport the resulting bounded injective representative back to the derived category. |
| `DerivedCategory/Bounded/Devissage` | `BoundedDevissage.mem`, `mem_of_homology` | Reconstruct a bounded object from its Postnikov pieces `(singleFunctor A q).obj (H^q K)`, retaining the cohomological shift instead of assuming the target property is shift-stable. |
| `DerivedCategory/InjectiveAmplitude/Bounded` | the fixed-bound and finite forms of `ofBoundedHomology`, `ofBoundedTerms`, and `ofBoundedRepresentative` | Take a common bound over finite support, totalize the resulting bounded family of finite injective resolutions, and transport finite injective dimension across the supplied representative isomorphism. |
| `DerivedCategory/InjectiveAmplitude/Ext` | forward Ext vanishing, the boundary reconstruction criterion, and the all-heart-object criterion | Compute shifted morphisms into a bounded K-injective representative.  For the reverse direction, truncate a bounded-below injective resolution at the upper endpoint; explicit t-bounds isolate the `EnoughInjectives` argument, while `EnoughProjectives` is used only to detect those bounds from all heart objects. |

## Acyclic Kernel

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Acyclic` | `DerivedCategory.Qh_kernel_eq_subcategoryAcyclic` | Apply the model-independent Verdier-kernel theorem to `DerivedCategory.Qh`, using Mathlib's localization instance and the retract stability of the homological kernel. |

`InjectiveResolution.lean` uses Mathlib's explicit
`DerivedCategory.Plus.Qh` localization and introduces only the concrete
composite `HomotopyCategory.Plus.Injective.toDerived`. Every remaining
deferred fact is proposition-valued.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/InjectiveResolution` | `Injective.toDerived.map_bijective`, `Injective.toDerived.full`, `Injective.toDerived.faithful` | Compute morphisms into a bounded-below injective complex after derived localization and register the canonical full/faithful facts. |
| `DerivedCategory/InjectiveResolution` | `InjectiveResolutionFunctor.Lift.isEquivalence` | Specialize the model-independent localization criterion to `DerivedCategory.Plus.Qh`. |
| `DerivedCategory/InjectiveResolution` | `InjectiveResolutionFunctor.toDerived.isEquivalence_of_resolution` | A fixed functorial resolution proves the injective-to-derived functor is an equivalence. |
| `DerivedCategory/InjectiveComparison` | `Injective.toDerived.isEquivalence` | Produce the preceding criterion from enough injectives; this instance is the canonical owner for typeclass search. |

## Extension Groups from Resolutions

`Ext/Resolution.lean` is parameterized by an arbitrary chosen `HasDerivedCategory` instance; it
does not install the standard model in a public type. The four component transports defining each
`extAddEquiv` are explicit. Their reported `sorryAx` is inherited from Prop-valued additive-law
fields such as `Iso.homCongrAddEquiv.map_add'`, not from the carrier functions or inverse maps.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Ext/Resolution` | additivity laws inherited by `CochainComplex.{InjectiveResolution,ProjectiveResolution}.extAddEquiv` | Verify that transport through shift comparisons, quasi-isomorphisms, and the homotopy-to-derived Hom equivalence preserves addition. |
| `DerivedCategory/Ext/SpectralSequence/Functor` | `Target.functor` and `Source.functor` identity/composition laws; mixed-variance and stage-inclusion naturality in `Ext.functor` | Prove that precomposition and shifted postcomposition preserve identities, composition, and the mixed-variance/stage-inclusion squares. The underlying functor objects and maps are explicit and do not choose resolutions or spectral-sequence comparison data. |

No public derived lift or chosen quasi-inverse is defined until its supporting
localization proof is discharged, so no non-Prop API here depends on a
`sorry` witness. The homotopy-level exactness, quasi-isomorphism inversion,
and model-independent localization criterion are documented next to their
owners in `HomotopyCategory/Injective/PROOF_DEBT.md`.

## Pointwise Derived Adjunctions

`Adjunction/Derived/Pointwise.lean` constructs the forward and backward maps
from the concrete fraction-colimit presentations. The public maps and Hom
equivalence contain explicit non-Prop data; their deferred obligations are
only compatibility, inverse, computation, and naturality propositions.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Adjunction/Derived/Pointwise` | `pointwiseDerivedHomForwardStage_naturality`, `pointwiseDerivedHomBackwardStage_naturality` | Descend the generator maps through refinement of right and left fractions. |
| `Adjunction/Derived/Pointwise` | `pointwiseDerivedHomBackward_forward`, `pointwiseDerivedHomForward_backward` | Prove the two explicitly constructed maps are inverse. |
| `Adjunction/Derived/Pointwise` | `pointwiseDerivedHomEquiv_isCanonical`, `pointwiseDerivedHomEquiv_spec` | Identify the explicit equivalence on denominator generators. |
| `Adjunction/Derived/Pointwise` | `pointwiseDerivedHomEquiv_naturality_left`, `pointwiseDerivedHomEquiv_naturality_right` | Establish naturality wherever the corresponding pointwise derived values are defined. |

## Derived-Limit Presentations

`Limit/Basic.lean` distinguishes concrete comparison data from the
proposition that a prescribed product map extends to a Milnor triangle.
`HasMilnorTriangle.WithMap.toTriangle` chooses only from a supplied
proof of that proposition; no unfinished data construction occurs there.
The `letI` bindings in `IsDerivedLimit` are intentional witness-local pins:
the product instance is stored in the particular `IsDerivedLimit` value and
there is no canonical ambient instance that could replace it globally.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Limit/Basic` | `HasMilnorTriangle.withMap`, `HasMilnorTriangle.WithMap.toTriangle_ι`, `HasMilnorTriangle.WithMap.toTriangle_mem_distTriang`, `HasMilnorTriangle.ObjectIso.mem_distTriang`, `HasMilnorTriangle.of_iso_ι`, `HasMilnorTriangle.of_iso_δ` | Recover the prescribed-map presentation of a Milnor triangle, specify the data selected from an existential presentation, and compute its transport along an isomorphism of the first object. |

## Derived-Limit Transport and Uniqueness

`Limit/Transport.lean` separates the explicit product and triangle maps from
their proposition-valued distinguishedness and compatibility laws. The data
components `HasMilnorTriangle.TowerIso.inclusion` and
`HasMilnorTriangle.TowerIso.connecting` have no `sorryAx`. The `letI` bindings
inside `IsDerivedLimit.ofTowerIso` are intentional witness-local pins: the
source product is stored by `h`, while the target product is constructed from
the particular tower isomorphism `e`; neither can be a global instance.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Limit/Uniqueness` | `IsDerivedLimit.existsIsoOverStages` | Complete the identity morphism of the common Milnor difference map to an isomorphism of distinguished triangles and identify every stage projection. |
| `DerivedCategory/Limit/Functoriality` | `HasMilnorTriangle.existsTriangleMorphism`, `HasMilnorTriangle.Morphism.exists_of_hom`, `IsDerivedLimit.existsMap` | Apply TR3 to a commuting square of Milnor difference maps, specialize naturality to a map of towers, and compute compatibility with stage projections without selecting the generally nonunique first component. |
| `DerivedCategory/Limit/Transport` | `HasMilnorTriangle.TowerIso.mem_distTriang`, `HasMilnorTriangle.ofTowerIso_ι`, `HasMilnorTriangle.ofTowerIso_δ`, `HasMilnorTriangle.WithMap.ofTowerIso` | Transport the two product terms of a Milnor triangle along the canonical product isomorphism and use naturality of the Milnor difference map. |
| `DerivedCategory/Limit/Transport` | `IsDerivedLimit.ofTowerIso_stageProjection`, `IsDerivedLimit.TowerIso.existsIsoOverStages`, `IsDerivedLimit.Comparison.ofTowerIso_comp_stageProjection`, `IsDerivedLimit.Comparison.ofTowerIso_derivedLimit` | Compute transported stage projections, combine transport with uniqueness, and expose the corresponding comparison-data computation rules. |

## Sequential Derived Limits and Tensor Factors

### Sequential pro-presentation quotients

`Pro/Sequential/CommonRefinement.lean` deliberately stops at the bijectivity proposition
`SequentialHom.quotientToHom_bijective`; it does not construct an inverse or a chosen
representative from that unfinished proof. `Sequential/Basic.lean` owns explicit representatives,
`Sequential/Realization.lean` maps them to the canonical pro-Hom, and
`Sequential/Quotient.lean` equips common-refinement classes with explicit identity and composition.
`Quotient/Functoriality.lean` and `Quotient/NatTrans.lean` add stagewise postcomposition and the
canonical class of a natural transformation.  Their data come from `Quotient.map` and
`Quotient.mk`; any reported `sorryAx` is confined to the relation and well-definedness proofs.

Likewise, `Pro/Sequential/DerivedLimit/Induced/{Limit,First}.lean` descends the explicit
representative maps with `Quotient.lift`.  It does not select a representative.  The `_mk`,
identity, and composition API exposes all downstream computations, while the only deferred input
to each non-Prop quotient eliminator is equality under common refinement.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Pro/Sequential/Basic` | representative naturality and identity/composition computation laws | Verify the explicit monotone reindexing and level-map payloads. |
| `Pro/Sequential/Realization` | `toHom_id`, `toHom_comp` | Compare the explicit representative algebra with identity and composition in `Pro C`. |
| `Pro/Sequential/CommonRefinement` | equivalence-relation laws, `toHom_surjective`, `toHom_refine`, `toHom_eq_iff`, `quotientToHom_bijective` | Identify common-refinement classes with canonical pro-morphisms without choosing an inverse from deferred existence. |
| `Pro/Sequential/CommonRefinement/Functoriality` | `Equivalent.map` | Prove common-refinement invariance under stagewise postcomposition without burdening the representative-level map leaf with quotient imports. |
| `Pro/Sequential/Quotient` | `SequentialHom.Equivalent.comp`, `Quotient.comp_mk`, `quotientToHom_id`, `quotientToHom_comp` | Show common-refinement equivalence is a congruence for composition and compute the comparison with actual pro-morphisms. |
| `Pro/Sequential/Quotient/Functoriality` | `Quotient.map_mk`, `map_id`, `map_comp`, `toHom_map_isIso` | Descend stagewise functoriality and transfer pro-isomorphisms through a target functor. |
| `Pro/Sequential/Quotient/NatTrans` | `Quotient.quotientToHom_ofNatTrans`, `ofNatTrans_id`, `ofNatTrans_comp`, `map_ofNatTrans` | Identify the canonical quotient class with `Pro.lim.map` and prove its functorial computations. |
| `Pro/Sequential/DerivedLimit/Milnor` | `milnorDifferenceCommSq` | Verify the explicit product maps commute with the two Milnor difference endomorphisms; no cokernel hypothesis is used at this layer. |
| `Pro/Sequential/DerivedLimit/{Limit,First}` | `limitMap_eq_of_equivalent`, `firstDerivedLimitMap_eq_of_equivalent` | Prove that the explicit inverse-limit and Milnor-cokernel maps depend only on the common-refinement class. |
| `Pro/Sequential/DerivedLimit/Induced/{Limit,First}` | quotient `_mk`, identity, composition, and `*_isIso` theorems | Compute the descended maps and prove that a class representing a pro-isomorphism acts invertibly. |

### Derived and tensor applications

`Limit/Sequential/DerivedFunctor.lean` exposes the canonical homotopy-based
total right derived functor. Its homotopy and cochain units live in the
`DerivedFunctor/Comparison` leaf. The base leaf depends only on a
`HasDerivedFunctor` derivability proposition; Grothendieck existence is
isolated in `DerivedFunctor/Grothendieck.lean`.
`Sequential/Pro.lean` packages the stage tower as
`DerivedLimit.Pro.realization : D(Seq A) ⥤ Pro(D(A))`. Its stagewise
pro-isomorphisms are the standard property
`MorphismProperty.isomorphisms.inverseImage realization`; the concrete
`representative` remains a computation view. `Sequential/Invariant.lean`
adds exactly the model law that derived inverse limit inverts this property.
The localization-lifted `DerivedEvaluation.derivedMap` has no `sorryAx`.
The whole declarations `DerivedEvaluation.diagramFunctor`,
`DerivedLimit.Pro.realization`, and `DerivedLimit.Pro.representative` inherit
`sorryAx` only through functoriality and naturality proof fields; their object
and morphism-component data are explicit. The neutral bridges
`Pro.SequentialHom.toHom_ofNatTrans` and `Pro.SequentialHom.toHom_map_ofNatTrans` identify a
natural-transformation representative and its stagewise image with the corresponding
`Pro.lim.map` morphisms.
`Limit/Tensor.lean` keeps `tensorRightFactor`, `tensorLeftFactor`, `tensor`,
and `tensorLeft` as concrete functors over explicit chosen
`HasDerivedCategory` instances. File-level `#print axioms` audits show that
these non-Prop constructions do not depend on `sorryAx`; shift/triangle laws
and pro-invariance are isolated in their own leaves.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Limit/Sequential/DerivedFunctor/Comparison` | `DerivedLimit.isRightDerived`, `DerivedLimit.cochainIsRightDerived` | Specialize the construction-neutral homotopy total-right-derived universal property to sequential inverse limit. |
| `DerivedCategory/Functor/Exact` | `ExactFunctor.MapDerivedCategory.{map_app_Q,map_id,map_comp,functor_obj,functor_map,mapIso.hom_app,mapIso.inv_app}` | Identify the localization lift on `Q.obj K` and prove that this 2-cell action preserves identities and vertical composition; the functor data itself is explicit. |
| `DerivedCategory/Functor/Exact/Composition` | `Functor.MapDerivedCategory.{compFunctorIso_hom_app_Q,compFunctorIso_inv_app_Q,compObjIso_hom_naturality,compObjIso_inv_naturality,compFunctorIso.app}` | Compute the localization-lifted compositor on `Q.obj K` and expose the naturality inherited from the canonical lifted natural isomorphism. |
| `CategoryTheory/Functor/Derived/Exact/Cochain` | `Functor.RightDerived.Exact.Cochain.isRightDerived` | Prove for every exact functor that its canonical `mapDerivedCategory` and cochain factorization satisfy the right-derived universal property; derived evaluation then obtains this instance by inference. |
| `DerivedCategory/FunctorCategory/DerivedEvaluation/Functoriality` | `FunctorCategory.DerivedEvaluation.{cochainMap,derivedMap}.{id,comp}` | Prove functoriality of the cochain and derived evaluation transformations with only the assumptions used by each level; the underived layer reuses `Functor.map_id` and `Functor.map_comp`. |
| `DerivedCategory/FunctorCategory/DerivedEvaluation/Naturality` | `FunctorCategory.DerivedEvaluation.derivedMap.{unit_fac,unit_app}` | Characterize the derived evaluation map by its canonical unit square. |
| `DerivedCategory/FunctorCategory/DerivedEvaluation/Diagram` | `FunctorCategory.DerivedEvaluation.familyFunctor` | Assemble the localization-lifted indexing maps into a functor valued in functors; `diagramFunctor` is its Mathlib `Functor.flip`, so the only deferred fields are the indexing identity and composition laws. |
| `DerivedCategory/Limit/Sequential/Stage/Functoriality` | `DerivedLimit.Stage.{transition,cochainTransition,derivedTransition}.{refl,comp}` | Prove identity and composition for arbitrary comparable stages at the underived, cochain, and derived levels. |
| `DerivedCategory/Limit/Sequential/Stage/Naturality` | `DerivedLimit.Stage.derivedTransition.{unit_fac,unit_app}`, `DerivedLimit.Stage.derivedStep.{unit_fac,unit_app}` | Specialize the right-derived natural-transformation universal property to arbitrary comparable stages. |
| `DerivedCategory/Limit/Sequential/Tower/Computation` | `DerivedLimit.Stage.tower.{obj,transitionMap,stepMap}`, `DerivedLimit.Stage.TowerFunctor.{obj,map_app,map_transition,map_step}` | Compute objects, arbitrary transitions, and morphism squares of the induced sequential tower. |
| `DerivedCategory/Limit/Sequential/Resolution` | `DerivedLimit.Stage.TowerFunctor.essSurj_of_resolution` | Reassemble a sequential tower of derived objects from chosen K-injective representatives and strictified transition maps. |
| `DerivedCategory/Limit/Sequential/KInjective` | `DerivedLimit.Stage.TowerFunctor.essSurj_of_enoughInjectives` | Apply the existing enough-injectives/exact-countable-products K-injective replacement theorem pointwise to the generic essential-surjectivity criterion. |
| `DerivedCategory/Limit/Sequential/Invariant` | `DerivedLimit.Pro.map_isIso` | Expose the selected `Pro.Invariant` model law through the standard theorem API. |
| `DerivedCategory/Limit/Sequential/Grothendieck` | `DerivedLimit.isDerivedLimit_of_tower`, `DerivedLimit.Pro.Invariant.ofGrothendieck` | Compare total right derived inverse limit with the stagewise derived tower and package pro-isomorphism invariance under Grothendieck hypotheses. |
| `DerivedCategory/Limit/Tensor/Triangulated` | `DerivedLimit.tensorLeft_map_distinguished` | Apply the fixed-left derived tensor and derived-limit triangulated instances to distinguished triangles. |
| `DerivedCategory/Limit/Tensor/Pro` | `DerivedLimit.tensorLeft_map_isIso` | Compose neutral `MorphismProperty.IsPreservedBy` data for fixed-left tensoring with the `Pro.Invariant` inversion law. |
| `Monoidal/FunctorCategory` | `Monoidal.FunctorCategory.monoidalPreadditive` | Verify the four additive whiskering laws pointwise for the monoidal functor category. |

## Canonical Delta Functor

The `DerivedCategory/DeltaFunctor` data are assembled entirely from Mathlib's
concrete `DerivedCategory.Q`, `triangleOfSESδ`, and its distinguished/naturality
theorems. Only its two computation lemmas are deferred proposition proofs.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/DeltaFunctor` | `DerivedCategory.Delta.functor_toFunctor`, `DerivedCategory.Delta.functor_δ` | Unfold the canonical delta-functor packaging of `DerivedCategory.Q` and its short-exact-sequence boundary map. |

## Cohomology Conservativity

`Homology/Conservative.lean` contains one proposition-valued criterion.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Homology/Conservative` | `DerivedCategory.isIso_iff_homology_map_isIso` | A cone with vanishing cohomology is zero, so the family of all cohomology functors jointly reflects isomorphisms. |

## Exact Discrete Coproducts

`Limit/CountableCoproduct.lean` exposes only coherent Prop-valued preservation and
existence instances.  Its colimit witness is assembled from Mathlib's canonical
`isColimitOfHasCoproductOfPreservesColimit`, so no new non-Prop choice is deferred.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Limit/CountableCoproduct` | `DerivedCategory.Coproduct.q_preservesCoproduct_of_exact` | Show that termwise exact discrete coproducts preserve quasi-isomorphisms and establish the coproduct universal property after localizing complexes. |
| `DerivedCategory/Limit/CountableCoproduct` | `DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact` | Choose representatives of a derived discrete family, transport the termwise coproduct cofan along their localization isomorphisms, and package the resulting colimit existence. |
| `DerivedCategory/Limit/CountableCoproduct` | `DerivedCategory.Coproduct.hasCountableCoproducts_of_countableAB4` | Specialize exact discrete coproduct existence to countable shapes from the reusable `CountableAB4` interface. |

## Products

`Limit/Products.lean` takes the chosen `HasDerivedCategory` explicitly.  Its
model-product construction is concrete and uses Mathlib's canonical
preserved-limit witness; only the preservation and existence facts remain
deferred.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Limit/Products` | `DerivedCategory.Product.modelFan_proj` | Compute the projections of the concrete representative-model fan. The K-injective specialization is documented with its complex-level owner in `CochainComplex/PROOF_DEBT.md`. |
| `DerivedCategory/Limit/Products` | `DerivedCategory.Product.q_preservesProduct_of_exact`, `hasProductsOfShape_of_exact` | Show that exact discrete products preserve quasi-isomorphisms and transport representative product cones to arbitrary derived families. |
| `DerivedCategory/Limit/Products` | `DerivedCategory.Product.hasProductsOfShape_of_grothendieck` | Construct arbitrary derived products from K-injective representatives in a Grothendieck abelian category; this does not assume that products in the abelian category are exact. |
| `DerivedCategory/Limit/Products` | `DerivedCategory.Product.homologyProductComparison_π`, `homologyProductComparison_isIso_of_exact` | Identify the transparent `Pi.lift` comparison with the maps induced by product projections and transport exact-product homology through the localization factorization. |

## Bounded-Below Sequential Derived Limits

`Limit/BoundedBelow.lean` states the bounded-below existence result at
Mathlib's canonical `DerivedCategory.Plus` owner.  The result is
proposition-valued; it does not choose a product, a K-injective resolution,
or a derived-limit object as public data.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Limit/BoundedBelow` | `DerivedCategory.Plus.exists_derivedLimit` | Choose bounded-below injective representatives of the stages, use K-injective products to construct the ambient product, and complete the Milnor difference map to a distinguished triangle. |

## Derived Truncation Factorization

`Truncation/Factorization.lean` separates zero detection for concentrated
objects from the two one-step truncation factorizations.  The finite-chain
statements in `Truncation/ComposableArrows.lean` are their iterative layer;
all five primitive obligations and both chain conclusions are Prop-valued.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Truncation/Factorization` | `Concentrated.hom_eq_zero_of_homologyMap_eq_zero`, the `TruncLE`/`TruncGE` zero-detection specializations | Use full faithfulness of `singleFunctor` and the natural homology comparison to detect a morphism between single-degree objects. |
| `DerivedCategory/Truncation/Factorization` | `TruncLE.exists_lift_of_homologyMap_eq_zero`, `TruncGE.exists_desc_of_homologyMap_eq_zero` | Apply exactness of the consecutive truncation triangles after killing their concentrated boundary morphism. |
| `DerivedCategory/Truncation/ComposableArrows` | derived and cochain `exists_truncLE`, `exists_truncGE` | Iterate the one-step factorizations and identify the total map after applying `DerivedCategory.Q`. |

## Lower Derived-Truncation Tower

`Truncation/Lower/Tower.lean` constructs `n ↦ τ≥(-n) K` without deferred
non-Prop data: `step`, `tower`, and `toStage` have no `sorryAx`. The standalone
index inequality and the cone compatibility remain proposition-valued proof
obligations. `Comparison` is the concrete data layer; its
`Comparison.Exists := Nonempty Comparison` companion deliberately does
not choose a product or Milnor presentation.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Truncation/Homology` | `DerivedCategory.isIso_homologyMap_truncGEπ_of_le` | Extend the equal-degree lower-truncation cohomology computation to every surviving degree. |
| `DerivedCategory/Truncation/Lower/Tower` | `index_succ_le`, `toStage_comp_transition` | Verify the integer indexing inequality and naturality of canonical lower-truncation projections. |
| `DerivedCategory/Truncation/Lower/Homology` | `isIso_homologyMap_toStage` | Specialize lower-truncation cohomology stability to the canonical sequential tower. |
| `DerivedCategory/Truncation/Lower/Comparison` | `Comparison.Exists.isDerivedLimit`, `Comparison.Exists.isIso_iff` | Forget concrete comparison data without choosing it, and prove simultaneous invertibility using eventual cohomology stability and conservativity. |

## Cohomology-In Subcategories

The four coefficient-valued cohomology functors and their `compιIso` comparisons are explicit
`ObjectProperty.lift` data and carry no whole-declaration proof placeholder.  Deferred work is
confined to proposition-valued membership, computation, and closure laws.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/CohomologyIn/Basic`, `CohomologyIn/Bounded` | `mem_iff`, `homology_mem`, `monotone` in the unbounded and three boundedness namespaces | Unfold the degreewise definition, project a full-subcategory witness, and transport membership along an inequality of coefficient properties. |
| `DerivedCategory/CohomologyIn/Structure` | `CohomologyIn.closedUnderIso`, `containsZero`, `stableUnderShift`, and the directional `zero_mem`/`shift_iff` lemmas | Use the cohomology isomorphisms induced by derived isomorphisms and shifts, and identify cohomology of a zero object. |
| `DerivedCategory/CohomologyIn/Closure` | `stableUnderRetractsOf`, `stableUnderRetracts`, `triangulated`, `closedUnderColimits` | Apply cohomology to retracts, the long exact sequence for a distinguished triangle, and preservation of the specified colimits degreewise. |
| `DerivedCategory/CohomologyIn/Homology*` | the four `functor.obj_obj` and `functor.map_hom` pairs | Reduce `ObjectProperty.lift` on objects and morphisms to the corresponding ordinary cohomology functor. |
| `ObjectProperty/Homological` | `FullSubcategory.liftIsHomological` | Reflect exactness through the faithful inclusion of an abelian full subcategory, giving a single reusable proof for every coefficient-valued homological lift. |
| `DerivedCategory/Bounded/CohomologyIn` | `Single.obj_mem`, `Single.functor.obj_obj`, `Single.functor.map_hom`, `Homology.hasFiniteSupport` | Show that the degree-zero embedding lands in the coefficient condition, compute its underlying object and map, and use boundedness to obtain finite shift support. `Single.functor`, `Single.compιIso`, and the four direction-specific `Homology.shiftSequence` instances are explicit data; any `sorryAx` visible in their audit is confined to their Prop-valued landing or structure laws. |
| `DerivedCategory/CohomologyIn/Comparison*` | the unbounded `functor.obj_obj`/`map_hom` pair and the two bounded-above comparison pairs | Reduce the full-subcategory lifts to the ordinary derived inclusion, first through the boundedness restriction and then through the cohomology condition. |
| `DerivedCategory/SerreQuotient/Bounded/Computation` | the `Plus`, `Minus`, and `Bounded` `functor.obj_obj`/`map_hom` pairs | Reduce each boundedness lift to the ordinary map on derived categories induced by the Serre quotient. |
| `DerivedCategory/SerreQuotient` | `Derived.Quotient.homologyIso_hom_naturality`, `homologyIso_inv_naturality` | Specialize the generic exact-functor homology comparison naturality to the Serre quotient. The natural isomorphism and its objectwise component are concrete aliases of `Functor.MapDerivedCategory.homologyFunctorIso`. |

## Shifted Hom Across T-Structure Bounds

`Ext/TStructure.lean` keeps the boundary comparison map and the zero-degree
single-object equivalence concrete. The latter is the composite of Mathlib's
shift-zero equivalence and the fully faithful `singleFunctor` hom equivalence;
it does not depend on a deferred proof. Only orthogonality, boundary
bijectivity, naturality, and computation propositions remain deferred.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Ext/TStructure` | `DerivedCategory.ShiftedHom.subsingleton_of_lt_sub`, `DerivedCategory.Single.ShiftedHom.subsingleton_of_neg` | Specialize generic t-structure orthogonality to the canonical derived t-structure and its single-degree objects. |
| `DerivedCategory/Ext/TStructure` | `DerivedCategory.ShiftedHom.Boundary.toHomology_bijective` | Truncate the source and shifted target to the boundary degree and identify the resulting heart morphism with the map on extremal homology. |
| `DerivedCategory/Ext/TStructure` | `DerivedCategory.ShiftedHom.Boundary.toHomology_precomp`, `toHomology_postcomp` | Establish naturality of the homology shift map in both derived-object arguments. |
| `DerivedCategory/Ext/TStructure` | `DerivedCategory.Single.ShiftedHom.zeroEquiv_symm_apply`, `zeroEquiv_apply_mk₀` | Compute the explicit zero-degree equivalence on morphisms embedded by `singleFunctor`. |

## Truncation Splittings

`TruncationSplitting.lean` contains only proposition-valued existence theorems. The shifted
cohomology families themselves are transparent definitions built from the canonical homology and
single-object functors.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/TruncationSplitting` | `ShiftedCohomology.Split.truncLT` | Inductively split each upper truncation using vanishing of higher extensions from the new cohomology degree to all earlier degrees. |
| `DerivedCategory/TruncationSplitting` | `ShiftedCohomology.Split.ofBounds` | Replace the final upper truncation by a derived object with prescribed lower and upper cohomological bounds. |
| `DerivedCategory/TruncationSplitting` | `ShiftedCohomology.Split.bounded` | Extract finite cohomological bounds from a bounded derived object and apply the interval splitting theorem. |
