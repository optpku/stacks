# AlgebraicTopology Shared Library — Architecture

## Overview

This directory provides reusable infrastructure for simplicial and cosimplicial methods,
extracted from Chapter 14 (Simplicial Methods) and Chapter 25 open-hypercovering applications of
the Stacks Project formalization.

Declarations are organized by **mathematical owner**, not by chapter or section number.

## Module Map

### Tier 1: General categorical constructions (`CategoryTheory/`)

| Module | Owner | Status | Key declarations |
|--------|-------|--------|-----------------|
| `../CategoryTheory/Arrow/Opposite.lean` | `Arrow.{opFunctor,unopFunctor,opEquivalence}` | ✅ (lightweight check) | Arrow-specialized access to Mathlib's comma-category duality, with symmetric object/square formulas and global equivalence instances |
| `../CategoryTheory/HomRel/Equiv.lean` | `HomRel.{Equiv,equivalences,equivalences_iff,equivalences_iff_exists_inverse}`, `Equiv.{map,toIso,refl,symm,trans,ofIso,ofQuotientIso,nonempty_iff_exists}` | ⚠️ (static audit after object-level bridge; lightweight recheck pending) | canonical structured and property-valued invertibility modulo a congruence, including the assumption-minimal bridge between equivalence of two objects and existence of an invertible-modulo-relation morphism |
| `../CategoryTheory/Functor/Equivalence/IsEquivalence/OfFaithful.lean` | `Functor.IsEquivalence.ofFaithful.{essSurj,comparison.{app,naturality,iso,iso.app},quasiInverse,equivalence,inverse}` | ⚠️ (static audit after component bridge; lightweight recheck pending) | assumption-minimal faithful/essentially-surjective equivalence criterion with explicit quasi-inverse data and a transparent component formula for the assembled comparison isomorphism |
| `../CategoryTheory/Functor/IndexedProduct/Basic.lean` | `Functor.{HasIndexedProd,HasIndexedProds,HasIndexedPowers}` with their `Op` and `OfIndex` families and tagged specialization instances | ⚠️ (static audit; lightweight recheck pending) | variance-independent existence owner, finite-/all-product constructors, positive-power specialization, restriction instances, and low-priority identity recovery; degreewise and fixed/uniform bridges are canonical global instances rather than downstream `letI` |
| `../CategoryTheory/Functor/IndexedProduct/Functoriality.lean` | `Functor.indexedProd.{mapHom,hom,indexHom,functor,indexFunctor,bifunctor}` | ✅ (lightweight check; Prop proof debt) | standard presheaf orientation with object/map/projection formulas and functoriality in both variables |
| `../CategoryTheory/Functor/IndexedProduct/Op.lean` | `Functor.indexedProd.op.{mapHom,hom,indexHom,functor,indexFunctor,bifunctor}` | ✅ (lightweight check; Prop proof debt) | independently importable opposite orientation used by cosimplicial cotensors |
| `../CategoryTheory/Functor/IndexedProduct/Op/HomFamily.lean` | `Functor.indexedProd.op.HomFamily.{IsCompatible,Compatible,precompose,postcompose,restrict,restrictEquiv,ofHom,toHom,homEquiv,functor,representableBy}` | ✅ (lightweight check; concrete family maps with Prop proof debt) | category-generic compatible families for the covariant-valued opposite orientation, with all three variance maps, index-isomorphism transport, interchange laws, projection formulas, and the representable universal property consumed by cosimplicial cotensors |
| `../CategoryTheory/Functor/IndexedProduct.lean` | compatibility umbrella for `IndexedProduct.{Functoriality,Op}` | ✅ (lightweight check) | preserves the historical import while leaf consumers select only the variance they use |
| `../CategoryTheory/Functor/IndexedProduct/HomFamily.lean` | `Functor.indexedProd.HomFamily.{IsCompatible,Compatible,precompose,postcompose,restrict,restrictEquiv,ofHom,toHom,homEquiv,functor,representableBy}` | ✅ (lightweight check) | category-generic compatible families with all three variance maps, index-isomorphism transport, interchange laws, the indexed-product universal property, and Mathlib-style representability |
| `../CategoryTheory/Functor/IndexedProduct/ConstHom.lean` | `Functor.homToConst`, `Functor.indexedProd.HomFamily.{constEquiv,constUliftEquiv}`, `Functor.indexedProd.constHom.{homEquiv,uliftEquiv}` with `{precomp,postcomp,restrict}` | ✅ (lightweight check) | category-generic constant-target cotensor-Hom equivalences in equal or independent index/Hom universes, with component formulas and all three variance laws at both the compatible-family and represented-Hom layers |
| `../CategoryTheory/Functor/IndexedProduct/Coyoneda.lean` | `Functor.indexedProd.coyoneda.{component,iso.{hom_app_π,inv_app_π},HomFamily.{eval,ofMap,evalEquiv},homEquiv.{ofIso},representableBy}`, with projection and variance formulas | ⚠️ (static audit; lightweight recheck pending) | explicit evaluation-right-adjoint comparison with symmetric natural-isomorphism projection formulas and fixed-target Mathlib-style representability, including transport from any plain-coyoneda index isomorphism and the cross-universe specialization of `indexedProd.constHom.uliftEquiv` |
| `../CategoryTheory/Functor/IndexedProduct/UliftCoyoneda.lean` | `Functor.indexedProd.uliftCoyoneda.{HomFamily.{eval,ofMap,evalEquiv},homEquiv,homEquiv.ofIso,representableBy}`, with projection and variance formulas | ⚠️ (static audit; lightweight check pending) | product-side universe-lifted Coyoneda evaluation under one fixed indexed-product hypothesis, including transport from any isomorphic indexing functor and a concrete Mathlib-style representability owner |
| `../CategoryTheory/Functor/IndexedCoproduct.lean` | `Functor.{HasIndexedCoprod,HasIndexedCoprods,HasIndexedCopowers}` and their tagged specialization instances; `Functor.indexedCoprod.{mapHom,obj,map,ι.map,homApp,homApp.naturality,hom,indexHomApp,indexHomApp.naturality,functor,hasCoproduct_const}` | ⚠️ (static audit; lightweight recheck pending) | degreewise indexed coproducts over any common indexing category, with fixed/uniform existence classes, canonical global projection bridges, constant-family coproduct inference, explicit reindexing maps, injection formulas, and both-variable functoriality |
| `../CategoryTheory/Functor/IndexedCoproduct/HomFamily.lean` | `Functor.indexedCoprod.HomFamily.{IsCompatible,functor,postcompose,precompose,restrict,restrictEquiv,homEquiv,corepresentableBy}` | ⚠️ (static audit; lightweight recheck pending) | arbitrary-index-category compatible families, all three variance maps and interchange laws, transport across index isomorphisms, one canonical postcomposition theorem for the Hom equivalence, and corepresentability |
| `../CategoryTheory/Functor/IndexedCoproduct/UliftYoneda.lean` | `Functor.indexedCoprod.uliftYoneda.{HomFamily.{eval,ofMap,evalEquiv},homEquiv,homEquiv.ofIso,corepresentableBy}`, with injection and variance formulas | ✅ (lightweight check; Prop proof debt) | category-generic coproduct-side Yoneda evaluation with only one fixed indexed coproduct hypothesis, including transport from any isomorphic indexing presheaf; standard-simplex copowers are notation-level specializations |
| `../CategoryTheory/Functor/IndexedCoproduct/Tensor.lean` | `Functor.HasIndexedCoprod.tensor`, `Functor.HasIndexedCoprods.tensor`, `Functor.indexedCoprod.{tensorToIteratedApp,tensorToIterated,iteratedToTensorApp,iteratedToTensor,tensorIso}` | ✅ (lightweight check) | category-generic coproduct Fubini API, with one canonical fixed-goal instance, explicit uniform construction, symmetric component formulas, and tensor naturality |
| `../CategoryTheory/Functor/IndexedCoproduct/ConstHom.lean` | `Functor.homFromConst`, `Functor.indexedCoprod.HomFamily.{constEquiv,constUliftEquiv}`, `Functor.indexedCoprod.constHom.{homEquiv,uliftEquiv}` with `{postcomp,precomp,restrict}` | ✅ (lightweight check) | category-generic constant-source tensor-Hom equivalences in equal or independent index/Hom universes, with component formulas and all three variance laws at both the compatible-family and represented-Hom layers |
| `../CategoryTheory/Functor/LeftKanExtension/ColimitMap.lean` | `Functor.LeftKanExtension.{unitIso,colimitMap,objIsoColimit.{ι_inv,ι_hom,map,ι_map}}` | ✅ (lightweight check; `unitIso` data clean) | `colimitComparison` specialization for pointwise left Kan extensions, together with the singular fully-faithful unit isomorphism and symmetric injection formulas |
| `../CategoryTheory/Functor/LeftKanExtension/Colimits.lean` | `Functor.LeftKanExtension.{diagram,colimit,coprod,pushout}` | ✅ (lightweight check; explicit payloads with Prop proof debt) | arbitrary colimits, binary coproducts, and pushouts of individually chosen left Kan extensions, with explicit descent maps, Mathlib-oriented preservation comparisons, and no global left-Kan-extension functor hypothesis |
| `../CategoryTheory/Functor/RightKanExtension/LimitMap.lean` | `Functor.RightKanExtension.{counitIso,limitMap,objIsoLimit.{hom_π,inv_π,map,map_π}}`, `Functor.{ranObjObjIsoLimit_map,ranObjObjIsoLimit_map_π}` | ✅ (lightweight check; `counitIso` data clean) | endpoint-minimal limit comparisons and chosen-extension coordinates, together with the singular fully-faithful counit isomorphism and the missing map closure for Mathlib's canonical `ranObjObjIsoLimit` coordinates |
| `../CategoryTheory/Functor/RightKanExtension/Transitivity.lean` | `Functor.RightExtension.precomp₂.{isKan,isKanOf,isKan_iff,isKan_iff_iso,isKan_iff_of_eq}` | ✅ (lightweight check; `precomp₂` data clean) | the right-handed counterpart of Mathlib's left-extension pasting API, with property-level pasting and cancellation that do not expose data-bearing universal witnesses |
| `../CategoryTheory/Functor/RightKanExtension/Limits.lean` | `Functor.RightKanExtension.{map,diagram,limit,prod,pullback}` | ✅ (lightweight check; Prop proof debt) | arbitrary limits, binary products, and pullbacks of individually chosen right Kan extensions, with explicit lifts and no global right-Kan-extension functor hypothesis |
| `../CategoryTheory/Functor/KanExtension/AtImage.lean` | `Functor.{LeftKanExtension,RightKanExtension}.AtImage` | ✅ (lightweight check) | symmetric exact-value isomorphisms at objects in the image of a fully faithful functor, arbitrary-leg formulas, and pointwise unit/counit `IsIso` instances |
| `../Algebra/Homology/HomologicalComplex/Double.lean` | `HomologicalComplex.double.{map,functor,ι,π,shortComplex,degreewiseSplitting,acyclic_of_isIso}` | ✅ (lightweight check) | arrow-functorial two-term complexes under the minimal local endpoint inequality, with a natural endpoint row, explicit degreewise splitting, and short exactness in abelian categories |
| `../Algebra/Homology/ChainComplex/TwoTerm.lean` | `ChainComplex.twoTerm.{upperIso,lowerIso,d,isZero_X,map,functor,ι,π,shortComplex,degreewiseSplitting,acyclic_of_isIso}` | ✅ (lightweight check) | representation-independent two-term chain complexes for an arbitrary differential in consecutive natural degrees |
| `../Algebra/Homology/ChainComplex/Disk.lean` | `ChainComplex.disk.{upperIso,lowerIso,d,isZero_X,map,functor,ι,π,shortComplex,degree,degreewiseSplitting,acyclic}` | ✅ (lightweight check) | canonical identity-differential disk complexes as a compact specialization of `ChainComplex.twoTerm` |
| `../CategoryTheory/Limits/FunctorCategory/Pointwise/Basic.lean` | `Limits.FunctorCategory.evaluation.{limitIso,colimitIso}` with projection/inclusion and `{map,inv_map}` APIs | ✅ (lightweight check; comparison data clean, Prop proof debt) | fixed-diagram evaluation comparisons under exactly Mathlib's pointwise `HasLimit`/`HasColimit` Pi-instances, without a redundant wrapper class or competing functor-category instance |
| `../CategoryTheory/Limits/FunctorCategory/Pointwise/Product.lean` | `Limits.FunctorCategory.{HasPointwiseProduct,Binary.HasPointwiseProduct,pointwise.{product,binaryProduct,pi,pair},evaluation.{piIso,productIso}}` | ✅ (lightweight check; comparison data clean, Prop proof debt) | arbitrary and binary pointwise-product producers and shape-specific projection/map adapters built from the generic fixed-limit comparison |
| `../CategoryTheory/Limits/FunctorCategory/Pointwise/Coproduct.lean` | `Limits.FunctorCategory.{HasPointwiseCoproduct,Binary.HasPointwiseCoproduct,pointwise.{coproduct,binaryCoproduct,sigma,pair},evaluation.{sigmaIso,coproductIso}}` | ✅ (lightweight check; comparison data clean, Prop proof debt) | named arbitrary and binary pointwise-coproduct instances and shape-specific inclusion/map adapters built from the generic fixed-colimit comparison |
| `../CategoryTheory/Limits/FunctorCategory/Pointwise/Pullback.lean` | `Limits.FunctorCategory.{HasPointwisePullback,pointwise.{pullback,cospan},evaluation.{pullbackIso,pullbackMap}}` | ✅ (Prop proof debt) | pointwise-pullback producer, evaluated-cospan instances, comparison isomorphisms, and explicit maps between evaluated pullbacks |
| `../CategoryTheory/Limits/FunctorCategory/Pointwise/Pushout.lean` | `Limits.FunctorCategory.{HasPointwisePushout,pointwise.{pushout,span},evaluation.{pushoutIso,pushoutMap}}` | ✅ (Prop proof debt) | pointwise-pushout producer, evaluated-span instances, comparison isomorphisms, and explicit maps between evaluated pushouts |
| `../CategoryTheory/Limits/Shapes/Biproducts/Diagonal.lean` | `Limits.biproduct.{diagonal,diagonal_obj,diagonal_map}`, `Limits.biproduct.diagonal.{ι,π}` with naturality and component APIs | ✅ (lightweight check; deterministic object/map and coordinate payloads with Prop proof debt) | category-generic constant-family biproduct endofunctor under the exact objectwise `HasBiproduct` Pi-instance, shared by the epic skeleton and monic coskeleton coefficient models |
| `../CategoryTheory/Limits/Shapes/Coproducts/Diagonal.lean` | `Limits.Sigma.{diagonal,diagonal_obj,diagonal_map}`, `Limits.Sigma.diagonal.ι` with naturality and component APIs | ✅ (lightweight check; deterministic object/map and coordinate payloads with Prop proof debt) | category-generic constant-family coproduct endofunctor under the exact objectwise `HasCoproduct` Pi-instance, used directly by Eilenberg--MacLane coefficient-summand decompositions |
| `../CategoryTheory/Limits/Shapes/Products/Diagonal.lean` | `Limits.Pi.{diagonal,diagonal_obj,diagonal_map}`, `Limits.Pi.diagonal.π` with naturality and component APIs | ✅ (lightweight check; deterministic object/map and coordinate payloads with Prop proof debt) | strictly dual constant-family product endofunctor under the exact objectwise `HasProduct` Pi-instance |
| `../CategoryTheory/Limits/Shapes/Products/HomEquiv.lean` | `Limits.{Pi,Sigma}.homEquiv`, `Limits.{prod,coprod}.homEquiv` with coordinate, inverse, and composition APIs | ✅ (Prop proof debt) | category-generic indexed product and coproduct universal properties as explicit Hom equivalences; binary APIs are walking-pair specializations rather than independent owners |
| `../CategoryTheory/Limits/WidePullback/Finite.lean` | `Limits.HasPullbacks.widePullbackShape`, `Limits.HasPushouts.widePushoutShape` | ✅ (Prop proof debt) | shape-level finite wide-pullback limits from pullbacks and the strictly dual wide-pushout colimits, including the empty family without introducing an aggregate typeclass cycle |
| `../CategoryTheory/Limits/FiniteNonempty/Products.lean` | `FiniteNonempty.{extendProductCone,productCone,hasProductFinSucc,extendCoproductCocone,coproductCocone,hasCoproductFinSucc}`, `Limits.{productOfEquiv,coproductOfEquiv,hasProduct_of_finite_of_nonempty,hasCoproduct_of_finite_of_nonempty}` | ✅ (lightweight check; concrete data audit clean) | explicit positive finite product/coproduct recursion and arbitrary finite-nonempty reindexing, isolated from equalizer, pullback, and TFAE criteria so objectwise consumers import only the construction layer |
| `../CategoryTheory/Limits/FiniteNonempty/Criteria.lean` | `HasFiniteNonemptyLimits.BinaryProducts`, `HasFiniteNonemptyColimits.BinaryCoproducts` | ✅ (lightweight check; Prop proof debt) | symmetric finite-nonempty limit and colimit characterizations by connected shapes, equalizers/coequalizers, and pullbacks/pushouts, layered above the explicit product constructors |
| `../CategoryTheory/Limits/Shapes/PositivePowers.lean` | `Limits.HasPositivePowers`, `HasPositivePowers.{indexEquiv,hasProductOfFinite,ofHasBinaryProducts}` | ✅ (lightweight check; concrete witnesses clean) | objectwise nonempty finite powers without a terminal object or products of unrelated objects; finite index normalization and the binary-product constructor live at this minimal level |
| `../CategoryTheory/Limits/Over/FiniteConnected.lean` | `Over.{hasFiniteConnectedLimits,Forget.preservesFiniteConnectedLimits,mapForget.preservesLimitsOfShape,Map.preservesFiniteConnectedLimits}` | ✅ (lightweight check; concrete instances clean) | slice finite-connected limits, forgetful preservation, and postcomposition preservation, including the reusable natural-isomorphism bridge that avoids local instance pins |
| `../CategoryTheory/MorphismProperty/Limits.lean` | `MorphismProperty.IsStableUnderProductsOfShape.piMap`, `MorphismProperty.IsStableUnderCoproductsOfShape.sigmaMap` | ✅ (lightweight check) | symmetric endpoint-minimal elimination APIs for product- and coproduct-stable morphism properties |
| `../CategoryTheory/MorphismProperty/LiftingProperty/ChosenLift.lean` | `HasLiftingProperty.{liftStruct,lift}`, `HasLiftingProperty.lift.{fac_left,fac_right}` | ✅ (lightweight check) | full chosen lifting data from an explicit lifting-property witness, without installing a local `CommSq.HasLift` instance |
| `../CategoryTheory/MorphismProperty/LiftingProperty/Splitting.lean` | `HasLiftingProperty.{initialSq,terminalSq,splitEpi,splitMono}` | ✅ (lightweight check) | symmetric initial/terminal lifting squares and axiom-clean chosen split epi/mono data; the non-Prop splitting maps depend only on canonical choice |
| `../CategoryTheory/MorphismProperty/LiftingProperty/Sequence.lean` | `MorphismProperty.rlp.limitProjection` | ✅ (Prop proof debt) | right lifting properties are preserved by every inverse-sequence limit projection, with the stage explicit |
| `../CategoryTheory/MorphismProperty/LiftingProperty/FilteredColimit.lean` | `MorphismProperty.rlp.{arrowColimit,colimitsOfShape,filteredColimits}` | ✅ (lightweight check) | right lifting properties against arrow-category-compact tests, from a fixed-diagram eliminator through shape-wide and uniform filtered-colimit layers |
| `SimplicialSet/Arrow/Presentable.lean` | `SSet.Arrow.{isFinitelyPresentable,compact}` | ✅ (lightweight check) | finite source and target make an arbitrary simplicial-set arrow finitely presentable and compact for filtered colimits of prescribed universe sizes |
| `SimplicialSet/TrivialKanFibration.lean` | `SSet.modelCategoryQuillen.I.rlp.{le_fibrations,boundary.{hasLiftingProperty,of_zero_surjective,iff_zero_surjective},zero.surjective}` | ✅ (lightweight check; Prop proof debt) | the boundary-inclusion RLP and its source-facing decomposition into vertex surjectivity and positive-dimensional boundary fillers |
| `SimplicialSet/TrivialKanFibration/Coskeletal.lean` | `SSet.modelCategoryQuillen.I.rlp.coskeletal.{ofIsIso,ofBijective}` and their `.explicit` companions | ✅ (lightweight check; Prop proof debt) | categorical and concrete degreewise criteria between coskeletal simplicial sets, with low-argument instance-driven owners and clearly named explicit-premise bridges |
| `SimplicialSet/TrivialKanFibration/CechNerve.lean` | `SSet.modelCategoryQuillen.I.rlp.augmentedCechNerve.{of_epi,of_surjective}` | ✅ (Prop proof debt) | a categorical `TypeCat` epimorphism owner for Cech-nerve augmentations, plus the source-facing raw-surjection bridge, isolated from the base boundary and coskeletal APIs |
| `SimplicialSet/TrivialKanFibration/FilteredColimit.lean` | `SSet.modelCategoryQuillen.I.{arrowCompact,rlp.{filteredColimit,filteredColimits}}` | ✅ (lightweight check) | boundary-arrow compactness is a thin specialization of `SSet.Arrow.compact`, and its right lifting property is stable under filtered colimits without importing the independent product-closure API |
| `../CategoryTheory/Comma/Over/FullyFaithful.lean` | `CostructuredArrow.overEquivalence.ofFullyFaithful` | ✅ (lightweight check) | universe-general fully faithful costructured-arrow to slice equivalence, independent of presheaf presentations |
| `../CategoryTheory/RepresentablePresheaf/Elements/OverEquivalence.lean` | `RepresentablePresheaf.Elements.overEquivalence` and its object/map computations | ✅ (Prop proof debt) | lightweight representable category-of-elements equivalence with the corresponding slice category |
| `../CategoryTheory/RepresentablePresheaf/Elements/Fibered.lean` | `RepresentablePresheaf.Elements.{comparison,fiberedEquivalence}`, `comparison.{inverse,quasiInverse}` | ✅ (Prop proof debt) | optional bundled equivalence over the base with an explicit inverse and quasi-inverse data; no non-Prop witness is selected from the placeholder equivalence instance |
| `../CategoryTheory/RepresentablePresheaf.lean` | `Functor.RepresentableBy.{map,homEquiv_map,map_id,map_comp}` | ✅ (Prop proof debt) | choice-free maps between explicit representing objects and their functoriality API |
| `SimplicialObject/CostandardSimplex.lean` | `CosimplicialObject.Truncated.coyoneda.{objEquiv,iso,iso_app}`, `SimplicialObject.Truncated.coyoneda.{truncation.{hasIndexedProd,constHasIndexedProd},isoApp,iso,iso_app,iso.{hom_app_π,inv_app_π},representableBy,homEquiv}` | ⚠️ (static audit; lightweight recheck pending) | truncated costandard-simplex restriction, low-priority full-to-truncated existence bridges, direct natural-isomorphism component formulas, symmetric projection formulas, and an unlifted representation whose Hom equivalence is the source-facing view |
| `SimplicialObject/Truncated/Skeleton/Degreewise.lean` | `SimplicialObject.Truncated.skeleton.degree.{Index,diagram,isoColimit,colimitMap}`, `degree.inRange.{Index,diagram,iso}`, `inRange.iso.{hom,ι_inv,unit}`, `colimitMap.{ι,id,comp}`, `isoColimit.{injection_inv,injection_hom,map,injection_map}` | ✅ (lightweight check; `inRange.iso` data clean) | assumption-free in-range colimit coordinates retain the range proof needed for canonical instance inference; the objectwise unit bridge connects them to one chosen pointwise skeleton without a category-wide extension hypothesis |
| `SimplicialObject/Truncated/Skeleton/Colimits.lean` | `SimplicialObject.Truncated.skeleton.{diagram,colimit,coprod,pushout}` | ✅ (lightweight check; explicit payloads with Prop proof debt) | singular objectwise skeleton colimit comparisons under exactly the chosen skeleta and source/target colimits involved; coproduct and pushout injection formulas avoid any category-wide skeleton hypothesis |
| `SimplicialObject/Truncated/Coskeleton/Degreewise.lean` | `SimplicialObject.Truncated.coskeleton.degree.{Index,diagram,isoLimit,limitMap}`, `degree.inRange.{Index,diagram,iso}`, `inRange.iso.{hom,inv_π,counit}`, `limitMap.{π,id,comp}`, `isoLimit.{hom_π,inv_π,map,map_π}` | ✅ (lightweight check; `inRange.iso` data clean) | strictly dual assumption-free in-range limit coordinates retain the range proof needed for canonical instance inference; the objectwise counit bridge connects them to one chosen pointwise coskeleton without a category-wide extension hypothesis |
| `SimplicialObject/Truncated/Coskeleton/Limits.lean` | `SimplicialObject.Truncated.coskeleton.{counit,map,diagram,limit,prod,pullback}` | ✅ (lightweight check; Prop proof debt) | objectwise coskeleton limit comparisons under exactly the chosen coskeletons and source/target limits involved; product and pullback projection formulas are direct downstream interfaces |
| `SimplicialObject/Truncated/Coskeleton/Preserves.lean` | `SimplicialObject.Truncated.coskeleton.comp.{matching.preservesLimitsOfShape,preservesPointwise,isoApp,iso}` | ✅ (lightweight check; Prop proof debt) | coefficient functors preserving finite connected limits preserve each matching shape and commute with every positive coskeleton; objectwise and natural comparisons share counit computation lemmas, with slice forgetful functors only a downstream specialization |
| `Cech/OrderedIndex.lean` | OrderedCechIndex | ✅ (Prop proof debt) | strictly increasing Cech tuples and deletion computation |
| `Cech/Existence.lean` | `Arrow.{HasCechNerve,HasCechConerve}`, `HasCechNerve.{ofPullbacks,op,unopFunctor,opFunctor_iff,unopFunctor_iff}`, `HasCechConerve.{ofPushouts,op,opFunctor,opFunctor_iff,unopFunctor_iff}` | ✅ (lightweight check) | exact arrowwise availability predicates, automatic construction from pullbacks or pushouts through finite wide limits, and symmetric named opposite-arrow equivalences without typeclass cycles |
| `Cech/Conerve/Opposite/Iso.lean` | `Arrow.cechConerve.opposite.{component.iso,iso,iso.{hom_app,inv_app,hom_naturality,map,id}}` | ⚠️ (static audit; lightweight recheck pending) | componentwise and natural comparisons with the opposite Cech nerve, including symmetric component formulas and naturality under arbitrary commutative squares through `Arrow.opFunctor` |
| `Cech/Nerve/SplitEpi/Section.lean` | `SplitEpi.cechNerve.{sectionEndomorphism.arrowHom,sectionMap.{app,app_base,app_π,hom,augmented}}` | ✅ (lightweight check; Prop proof debt) | bundled Čech-nerve section, symmetric base/vertex coordinate formulas, explicit arrow-square and augmentation coherence laws, and augmentation computations |
| `Cech/Nerve/SplitEpi/Homotopy.lean` | `SplitEpi.cechNerve.{sectionEndomorphism.homotopy,sectionEndomorphism.homotopy.hom,augmentation.{comp_section.homotopic_id,homotopyEquiv.{hom,inv}},sectionMap.comp_augmentation.homotopic_id}` | ⚠️ (static audit; lightweight check pending) | the canonical extra-degeneracy homotopy is transported to the semantic section endomorphism through `SimplicialObject.Homotopy.cast`; semantic relation laws feed the structured equivalence directly, and both map projections are exposed without duplicate aliases |
| `Cech/Conerve/SplitMono/Retraction.lean` | `SplitMono.cechConerve.{retractionEndomorphism.arrowHom,retraction.{hom,augmented,hom_eq_opposite}}` | ✅ (lightweight check; Prop proof debt) | bundled Čech-conerve retraction, symmetric head/vertex coordinates, retraction-induced arrow endomorphism, and the explicit opposite-section comparison bridge |
| `Cech/Conerve/SplitMono/Homotopy.lean` | `SplitMono.cechConerve.{retractionEndomorphism.{opposite.{conjugate_source,conjugate_identity},homotopy.hom},retraction.comp_coaugmentation.homotopic_id,coaugmentation.{comp_retraction.homotopic_id,homotopyEquiv.{hom,inv}}}` | ⚠️ (static audit; lightweight check pending) | opposite-arrow contraction is transported by comparison-isomorphism conjugation and `DeltaOneHomotopy.cast`; semantic relation laws feed the structured equivalence directly, the projection is named `.hom`, and no redundant compatibility aliases remain |
| `SimplexCategory/EpiMono.lean` | `SimplexCategory.{EpiHom,MonoHom}`, `EpiHom.{hom,precomp}`, `MonoHom.{hom,postcomp}`, and their epi/mono and finite-type instances | ✅ (lightweight check; concrete carriers clean) | coefficient-free bundled epi and mono simplex morphisms with fixed endpoints, with symmetric Option-valued partial composition, success/failure specifications, and unit/composition laws independently importable by Kan-extension coordinates and Dold-Kan combinatorics |
| `SimplexCategory/EpiMono/Biproduct.lean` | `SimplexCategory.{EpiHom,MonoHom}.hasBiproduct` | ✅ (lightweight check; canonical instance data clean) | preadditive biproduct instances over the finite epic and monic simplex-morphism index types, isolated from the coefficient-free combinatorial owner |
| `SimplexCategory/Truncated/EpiMono.lean` | `SimplexCategory.Truncated.{mono_iff_injective,epi_iff_surjective,mono_iff_mono_hom,epi_iff_epi_hom,hom_mono,hom_epi}`, `Truncated.inclusion.{preservesMonomorphisms,preservesEpimorphisms}` | ✅ (lightweight check; Prop proof debt) | canonical epi/mono comparison for full-subcategory morphisms, with one-way underlying instances and no instance cycle |
| `SimplexCategory/Truncated/Finite.lean` | `SimplexCategory.Truncated.{objEquivToFun,objEquivInvFun,objEquiv}`, `matchingIndex.{objEquivToFun,objEquivInvFun,objEquiv}`, `Truncated.inclusion.costructuredArrow.{objEquivToFun,objEquivInvFun,objEquiv}`, and their finite-category instances | ✅ (lightweight check) | component-first coordinate equivalences and canonical finite-category instances for truncated-simplex, matching, and costructured-arrow indexing categories |
| `SimplexCategory/Truncated/Zero.lean` | `SimplexCategory.Truncated.{fromZero,toZero,zeroIso}` with symmetric map formulas | ✅ (Prop proof debt; explicit morphism payloads) | the concrete initial/terminal maps in the zero-truncated simplex category and their canonical isomorphism, without equality transport, chosen objects, or local instances |
| `SimplicialObject/Truncated/KanExtension/{Pointwise,Between}.lean`; aggregate `SimplexCategory/Truncated/KanExtension.lean` | singular `SimplicialObject.Truncated.{HasSkeleton,HasPointwiseSkeleton,HasCoskeleton,HasPointwiseCoskeleton}`, their plural and `Between` analogues, chosen `.{skeleton,coskeleton}`, and the complete unit/counit, universal Hom-equivalence, and map APIs | ⚠️ (owner relocation and semantic split; lightweight recheck pending) | objectwise Kan-extension data now lives under the simplicial-object namespace it constructs; the full-inclusion and between-level chosen objects are independently importable, while the historical simplex-category path is only a compatibility facade |
| `SimplexCategory/Truncated/KanExtension/FiniteInstances.lean` | `inclusion.pointwise.{left,right}.kanExtension` | ⚠️ (semantic split; lightweight recheck pending) | finite (co)limits supply the full-inclusion pointwise Kan-extension instances in an instance-only leaf, so objectwise API users do not acquire ambient finite-limit assumptions or indexing-category infrastructure |
| `SimplexCategory/Truncated/KanExtension/Between/Transfer.lean` and `SimplicialObject/Truncated/KanExtension/Between/Restriction.lean`; aggregate `SimplexCategory/Truncated/KanExtension/Between.lean` | `incl.{structuredArrowEquiv,costructuredArrowEquiv,pointwise.{left,right}.{kanExtension,kanExtensions}}`, `Between.{coskeleton,skeleton}.restriction.iso.{hom_counit,inv_counit,unit_hom,unit_inv}` | ⚠️ (owner relocation and semantic split; lightweight recheck pending) | indexing-category equivalences and pointwise transfer stay under `SimplexCategory.Truncated`, while comparisons between chosen simplicial objects live under `SimplicialObject.Truncated.Between`; the one-way DAG prevents either owner from depending on its compatibility facade |
| `SimplexCategory/Truncated/KanExtension/FiniteConnected.lean` | `inclusion.costructuredArrow.initial.{map,to,isInitial}`, `inclusion.costructuredArrow.isConnected`, `inclusion.finiteConnected.pointwise.{left,right}.kanExtension` | ✅ (lightweight check; concrete indexing data clean) | a canonical initial object supplies connectedness for every skeleton indexing category, while positive matching indices use finite-connected limits; the leaf imports only the basic existence owner, so preservation/equivalence instances do not leak into consumers |
| `SimplicialObject/Truncated/StructureMaps.lean` | `SimplicialObject.Truncated.{δ,σ,δ_naturality,σ_naturality}` | ✅ (lightweight check; Prop proof debt) | source-facing top face and degeneracy maps over the canonical truncated-simplex morphisms, with simp/reassoc naturality for downstream diagram calculations |
| `SimplicialObject/Truncated/Matching/Diagram.lean` | `SimplicialObject.Truncated.matching.{index,diagram,face}` | ✅ (lightweight check) | structured-arrow matching index, diagram, and distinguished face objects |
| `SimplicialObject/Truncated/Matching/FaceFamily.lean` | `matching.FaceFamily.{Compatible,zero,succ,precomp,map}` | ✅ (lightweight check) | the coordinate-level matching-family owner, including source-object and truncated-object variance but no presheaf or cone packaging |
| `SimplicialObject/Truncated/Matching/FaceFamily/Presheaf.lean` | `FaceFamily.{precompHom,presheaf,presheafMapApp,presheafMap}`, `FaceFamily.presheaf.functor` and their object/map laws | ✅ (lightweight check) | packages compatible face families as a presheaf, then as a functor of the truncated simplicial object; coordinate-only consumers stay on the core leaf |
| `SimplicialObject/Truncated/Matching/FaceFamily/Cone.lean` | `matching.{index.{chosenMissing,factor},FaceFamily.{ofCone,ofCone.app,toConeApp,toConeApp.naturality,toCone,toCone.{app_of_factorization,face},coneEquiv,coneEquiv.{left_inv,right_inv},coneIso,coneIso.{hom_app,inv_app},coneRepresentableBy,coneRepresentableBy.{homEquiv_apply,homEquiv_symm_apply},limitCone,limitCone.{projection_app,projection_face,isLimit}}}` | ⚠️ (static audit; lightweight check pending) | explicit equivalence between compatible face families and matching cones, with deterministic least-gap coordinates, component-first construction, symmetric computation API, inverse representability coordinates, and representability-to-limit bridge |
| `SimplicialObject/Truncated/Matching/Limit.lean` | `Truncated.HasMatchingObjects.ofShape`, `matching.diagram.functor`, `matching.{map,functor}`, `matching.object.{isLimit,π,face,representableBy,universalFamily}`, `matching.functor.{π,face,yonedaIso}`, `matching.functor.yonedaIso.{naturality,app,hom_app,inv_app}` | ⚠️ (API namespace cleanup; lightweight recheck pending) | canonical shape-limit inference, endpoint-minimal pointwise matching maps, the uniform matching-object functor, natural projections, and symmetric natural representability coordinates including bundled-component reduction |
| `SimplicialObject/Truncated/Matching/Map.lean` | `SimplicialObject.matchingMap.{faceFamily,toObject,toObject_face,toObject_naturality,natTrans,natTrans_app,objectIso,comp_objectIso_hom}` | ✅ (lightweight check; Prop proof debt) | the Reedy matching map is exposed both as the coskeleton-unit component and as a map to the canonical matching limit; face coordinates, object naturality, and a bundled fixed-level natural transformation are available in one importable leaf |
| `SimplicialObject/Truncated/Matching/Representability.lean` | `matching.FaceFamily.representableBy.{universal,π,σ}`, `matching.object.{representableBy.π,representableBy.face}` | ⚠️ (semantic split; lightweight recheck pending) | representation-level universal faces and degeneracies, plus the canonical matching-limit specialization; consumers needing only matching coordinates avoid the extension construction |
| `SimplicialObject/Truncated/Matching/Extension/UniversalProperty.lean` | `matching.Extension`, `Extension.{changeRepresentation,obj,truncIso,topIso,isRightKanExtension,homEquiv,representableBy,isRepresentedBy,uniqueIso.{self,symm,trans},face,degeneracy}` | ✅ (lightweight check; Prop proof debt) | the source-independent universal interface for a one-step extension, with tagged structural projections, symmetric Hom coordinates, coherent uniqueness isomorphisms, and representation transport; the defining right-Kan field remains an automatic canonical instance |
| `SimplicialObject/Truncated/Matching/Extension/Construction.lean` | `Extension.ofPointwiseCoskeleton` | ✅ (lightweight check; concrete carrier data inherited from the pointwise coskeleton owner) | the deterministic pointwise-coskeleton producer is isolated from the proposition-only existence theorem; arbitrary representations are reached through the generic transport owner |
| `SimplicialObject/Truncated/Matching/Extension/PartialRightAdjoint.lean`; aggregate `Matching/Extension.lean` | `FaceFamily.partialRightAdjoint.{objDefined,source}`, `Extension.partialRightAdjoint.iso` | ⚠️ (semantic split; lightweight recheck pending) | representability-to-partial-right-adjoint bridge; the old path is compatibility-only and downstream files should import the narrow leaf they consume |
| `SimplicialObject/Truncated/Matching/SimplicialSet/Tuple.lean` | `matching.FaceFamily.Tuple.{Compatible,Tuple,π,map,functor,σ}`, `Tuple.{map_π,map_σ}`, `Tuple.functor.{π,σ}` | ⚠️ (semantic split; deterministic data audit) | explicit matching tuples, both coordinate families, and their functoriality; this combinatorial leaf has no matching-limit, representability, or coskeleton dependency |
| `SimplicialObject/Truncated/Matching/SimplicialSet/Representability.lean` | `Tuple.{toFaceFamily,ofFaceFamily,homEquiv,representableBy}`, `Tuple.functor.yonedaIso.*` | ⚠️ (semantic split; explicit data audit) | symmetric conversion between tuple maps and compatible face families, plus a naturally bundled representation with short component namespaces |
| `SimplicialObject/Truncated/Matching/SimplicialSet/Comparison.lean` | `Tuple.representableBy.{π,σ}`, `matching.object.tupleIso.*`, `matching.functor.tupleIso.*` | ✅ (lightweight check; Prop proof debt) | objectwise and natural comparison with canonical matching objects, with face and degeneracy coordinates in both directions |
| `SimplicialObject/Truncated/Coskeleton/Successor/SimplicialSet.lean`; aggregate `Matching/SimplicialSet.lean` | `trunc.cosk.succ.top.tupleIso.{face_hom,face_inv,degeneracy_hom,degeneracy_inv,naturality,natIso}` | ✅ (lightweight check; Prop proof debt) | successor-coskeleton specialization layered strictly after the generic tuple comparison, including a bundled natural comparison at the omitted degree; the old matching path is compatibility-only |
| `SimplicialObject/Truncated/Coskeleton/Truncation.lean` | `SimplicialObject.Truncated.coskeleton.ofLE.{hom,hom_counit,hom.isIso_of_le,iso,inv,iso_hom,iso_inv,hom_inv_id,inv_hom_id}`, `trunc.cosk.{functor,adj,homEquiv,homEquiv_apply,homEquiv_symm_apply,ranCompIso,ranIso,ranIso_app,adjunction}`, `cosk.ofLE.{inv,hom_inv_id,inv_hom_id,iso,iso_eq_objectwise,iso_hom,iso_inv,natIso,natIso_app,compIso,compIso_app}` | ⚠️ (static audit; lightweight recheck pending) | singular chosen-object comparisons use only the two required coskeleton instances; uniform instances are reserved for functorial right Kan extensions, whose Hom equivalence, comparison maps, and natural-isomorphism components are explicit in both directions |
| `SimplicialObject/Truncated/Coskeleton/Coskeletal.lean` | `SimplicialObject.{IsCoskeletal.{ofIso,ofIso.explicit,ofLE,ofLE.explicit,unit.isIso_of_le,unit.isIso_of_le.explicit},coskAdj.unit.{isIso_of_le,isIso_of_le.explicit}}`, `IsCoskeletal.truncation.{homEquiv,homEquiv.{apply,symm_apply},map_bijective,hom_ext}`, `Truncated.{cosk,coskeleton}.{isCoskeletal,isCoskeletal_of_le}` | ⚠️ (static audit; lightweight recheck pending) | isomorphism invariance and monotonicity from both singular and uniform coskeleton owners; the generic truncation classifier exposes restriction and the canonical right-Kan lift symmetrically without requiring a chosen category-wide coskeleton functor |
| `SimplicialObject/Skeletal.lean` | `SimplicialObject.{IsSkeletal.{ofIso,ofIso.explicit,ofLE,ofLE.explicit}}`, `IsSkeletal.{isUniversal,truncation.{homEquiv,homEquiv.apply,map_bijective,hom_ext}}` | ✅ (Prop proof debt) | intrinsic skeletal objects and their truncation classifier, with explicit-proof bridges kept alongside instance-driven forms |
| `SimplicialObject/Truncated/Skeleton/Skeletal.lean` | `Truncated.skeleton.{counit,unit_counit,isSkeletal_iff_isIso,counit.isIso,isSkeletal,isSkeletal_of_le,counit_eq_skAdj}`, `Truncated.sk.{isSkeletal,isSkeletal_of_le,counit.isIso_of_le}`, `IsSkeletal.counit.isIso_of_le.explicit`, `skAdj.counit.{isIso_of_isSkeletal,isIso_of_le,isIso_of_le.explicit}` | ⚠️ (static audit; lightweight check pending) | the singular chosen-object skeleton and the canonical `Truncated.sk` facade are separated; monotonicity and counit-isomorphism APIs are available in both instance and explicit-premise forms, symmetrically with coskeletons |
| `SimplicialSet/NerveCoskeletal.lean` | `CategoryTheory.Nerve.isCoskeletalOne`, `SSet.stdSimplex.isCoskeletalOne` | ✅ (lightweight check; Prop proof debt) | canonical one-coskeletality instances for thin nerves and standard simplices, leaving unit isomorphisms and Hom restriction to the generic Mathlib/ReasLib coskeletal API |
| `SimplicialObject/Truncated/Coskeleton/Successor.lean` | `SimplicialObject.Truncated.{successor.{inclusion,matching},HasMatchingObjects.{hasPointwiseCoskeletonSucc,hasPointwiseCoskeletonsSucc},trunc.cosk.succ.{top.iso,top.representableBy,extension}}` | ✅ (Prop proof debt; concrete extension fields clean) | matching limits are the canonical pointwise successor-coskeleton existence owner; the successor-index limit bridge is a priority-100 fallback, while Mathlib's pointwise-to-ordinary Kan-extension instance supplies the ordinary consequence, and the chosen extension is packaged as a matching extension |
| `SimplexCategory/GeneratorsRelations/Equivalence.lean` | `SimplexCategoryGenRel.{toSimplexCategory.isEquivalence,Restriction.{simplicial,cosimplicial}}` | ✅ (lightweight check) | canonical indexing equivalence and choice-free restriction functors with equivalence instances on simplicial and cosimplicial functor categories |
| `../CategoryTheory/Endofunctor/Iteration/{Natural,Positive,Center,Cosimplicial,Simplicial}.lean`; aggregate `Iteration.lean` | `Endofunctor.iterate.{oneIso,fold,unfold,map,functor,oneNatIso,addIso,indexIso,addNatIso}`, `IteratedEndofunctor.{obj,prependIso,compIso,splitIso,centerAt,centerAt.hom,point.{component,component_zero,component_succ,component_naturality,component_eq_unfold,app},face,degeneracy,coface,codegeneracy}` and the complete variance-symmetric relation APIs | ⚠️ (semantic split and dual API completion; lightweight recheck pending) | the import DAG is `Natural → Positive → {Center, Cosimplicial, Simplicial}`: natural-number iteration users avoid positive notation, and each inserted-map variance is independently importable; the two low-degree unit/counit laws and one (co)associativity law feed reusable all-degree mixed and (co)degeneracy identities, while every inserted map infers its endofunctor owner from the structural map |
| `../CategoryTheory/Endofunctor/ComonadResolution/{Construction,Augmentation,Evaluation}.lean` | `Comonad.simplicialResolution.{obj,map,δ,σ,homApp,homApp.naturality,hom,hom_app,hom.id,hom.comp,functor,realization,augmentation,augmented,augmentedMap,augmentedFunctor,evalFunctor,evalFunctor.map,eval,eval.degree,eval.map,augmentedMap.id,augmentedMap.comp}`, `Comonad.Realizes.{eq_simplicialResolution,iso,iso_hom_app,iso_inv_app,augmentedIso,augmentedIso.map,existsUnique}` with component formulas | ⚠️ (semantic split; lightweight recheck pending) | canonical resolution in the linear five-leaf DAG `Realization → Generators → Construction → Augmentation → Evaluation`; all comparison operations carrying `hU` are witness-first, while owner-only uniqueness remains explicit |
| `../CategoryTheory/Endofunctor/ComonadResolution/{Realization,Generators}.lean` | `EndofunctorResolution.{toComonad,toComonad.{simplicialResolution_eq,augmented_eq},simplicial.{map,resolution},Realization.{objIso,map.eq,splitIso,existsUnique,eq_resolution,augmentation,augmented}}` | ⚠️ (semantic split; lightweight recheck pending; `objIso` data clean) | reusable generator-level resolution, named raw-to-comonad comparisons, stable isomorphism-valued degree transports, strict realization specification, and typed counit-induced augmentation projections |
| `SimplicialObject/Augmented/ExtraDegeneracy.lean` | `Augmented.ExtraDegeneracy.{section_eq_fromZero,simplicialHomotopyEquiv,isHomotopyEquivalence}` | ✅ (lightweight check; Prop proof debt) | the standard initial-face extra-degeneracy adapter to the canonical `fromZero` section and a structured simplicial homotopy equivalence |
| `SimplicialObject/Augmented/LastExtraDegeneracy.lean` | `Augmented.LastExtraDegeneracy`, `LastExtraDegeneracy.{section_,section_app,section_comp_hom,splitEpi}` | ✅ (lightweight check; concrete section data clean, Prop proof debt) | the terminal-face extra-degeneracy convention, its canonical section, and split-epimorphism interface without identifying it with the standard initial-face convention |
| `SimplicialObject/Augmented/LastExtraDegeneracy/Homotopy.lean` | `LastExtraDegeneracy.{homotopy,simplicialHomotopyEquiv.{hom_inv_id,inv_hom_id,hom,inv,inv_eq_fromZero},isHomotopyEquivalence}` | ⚠️ (static audit; lightweight check pending) | the explicit final-face contraction and its structured equivalence owner, with all seven component identities tagged and the inverse laws grouped under the equivalence namespace |
| `../CategoryTheory/Endofunctor/ComonadResolution/ExtraDegeneracy.lean` | `Comonad.Realizes.{extraDegeneracy,lastExtraDegeneracy}` with conjugation formulas, `Comonad.Coalgebra.counitSplitEpi`, `Comonad.simplicialResolution.eval.splitCounit.{iteratedSection,zeroSection,degeneracy,extraDegeneracy}`, `Comonad.simplicialResolution.eval.extraDegeneracy` | ✅ (lightweight check; raw iterated-section data clean, Prop proof debt) | functorial transport of either endpoint convention from the canonical augmented resolution to any realization, plus standard extra degeneracies from the minimal datum `SplitEpi (G.ε.app X)` and coalgebra specialization |
| `../CategoryTheory/Endofunctor/ResolutionWhiskering/{Interchange,Center}.lean` | `EndofunctorResolution.Realization.interchange.{splitIso,component,homotopy,homotopic}`, `Realization.whisker.{component,homotopy,homotopic}` with endpoint, face, and degeneracy formulas | ⚠️ (semantic split; lightweight recheck pending) | independently importable realization-interchange and category-center whiskering homotopies; the compatibility facade imports both leaves |
| `../CategoryTheory/Center/Whiskering.lean`, `SimplicialObject/Augmented/Center.lean` | `CatCenter.{whiskerRight,whiskerLeft,augmentedApp}`, `CatCenter.whiskerRight.commSq`, `CatCenter.whiskerLeft.commSq` | ✅ (lightweight check) | category-center actions, identity-endofunctor normalization, and augmentation compatibility for arbitrary endofunctor-valued simplicial augmentations, independent of any resolution data |
| `../CategoryTheory/Adjunction/SimplicialResolution/{Construction,Contraction,Evaluation,Realization}.lean` | `Adjunction.SimplicialResolution.{obj,δ,σ,augmentation.app_zero,eval}`, `postcompose.{eval,lastDegeneracy,lastExtraDegeneracy,inverse,homotopyEquiv,realization.{iso,lastExtraDegeneracy,inverse,homotopyEquiv}}`, and the symmetric `precompose` API | ⚠️ (semantic split; lightweight recheck pending) | leaf DAG `Construction → Contraction → {Evaluation, Realization}`; pointwise and functor-valued contractions keep the two endpoint conventions distinct, while arbitrary-realization transport consumes the witness-first `Comonad.Realizes.augmentedIso.map` API |
| `../CategoryTheory/Endofunctor/MonadResolution/{Realization,Generators,Construction,Augmentation,Evaluation}.lean` | `EndofunctorResolution.{CosimplicialRealization,toMonad,cosimplicial.{map,resolution}}`, `Monad.cosimplicialResolution.{obj,map,δ,σ,hom,functor,coaugmentation,augmented,eval}`, `Monad.Realizes.{iso,augmentedIso,augmentedIso.map}` | ⚠️ (semantic split; lightweight recheck pending) | dual five-leaf DAG `Realization → Generators → Construction → Augmentation → Evaluation`, with raw-to-monad bridges and witness-first realization comparisons |
| `../CategoryTheory/Endofunctor/MonadResolution/ExtraCodegeneracy.lean` | `Monad.Realizes.extraCodegeneracy`, `Monad.cosimplicialResolution.eval.splitUnit.{iteratedRetraction,zeroRetraction,codegeneracy,extraCodegeneracy}`, `Monad.cosimplicialResolution.eval.extraCodegeneracy` | ⚠️ (static audit; lightweight recheck pending) | contraction transport from any canonical image to an arbitrary realization, plus the assumption-minimal split-unit construction and monad-algebra specialization |
| `../CategoryTheory/Adjunction/CosimplicialResolution/{Construction,Contraction}.lean` | `Adjunction.CosimplicialResolution.{obj,δ,σ,coaugmentation.app_zero,eval,postcompose,precompose}`, `postcompose.{lastExtraCodegeneracy,inverse,homotopyEquiv}`, and the symmetric `precompose` API | ⚠️ (semantic split; lightweight recheck pending) | leaf DAG `Construction → Contraction`; formula, composition, and evaluation consumers avoid importing either endpoint contraction and its homotopy consequences |

### Tier 2: Simplicial/cosimplicial specializations (`AlgebraicTopology/`)

| Module | Owner | Status | Key declarations |
|--------|-------|--------|-----------------|
| `SimplicialObject/Copower.lean` | `SimplicialObject.{HasCopower,HasCopowers,copower}` | ✅ GREEN | SSet-indexed copower and truncated variant, without overloading global product notation |
| `SimplicialObject/Copower/Functor/{Object,Constant,Index,Bifunctor,Truncated}.lean`; aggregate `Functor.lean` | `copower.{homApp,hom,indexHomApp,indexHom,functor,indexFunctor,indexHom.natTrans,ofIndex,bifunctor,constFunctor}`, `HasCopowers.OfIndex`, and truncated analogues | ⚠️ (semantic split; lightweight check pending) | `Object` and `Index` own the two variance directions and their identity/composition laws; `Constant` is the assumption-minimal restriction, `Bifunctor` packages joint functoriality, and `Truncated` is an independent full analogue, so consumers avoid the compatibility facade |
| `SimplicialObject/Copower/Truncation.lean` | `SimplicialObject.copower.truncation.{hasCopower,constHasCopower,iso,indexHom,indexHom.{app,naturality,ι}}` | ✅ (Prop proof debt) | low-priority full-to-truncated existence bridges, the presentation isomorphism, and reusable reindexing data with component, naturality, and injection formulas |
| `SimplicialObject/Copower/ConstHom.lean` | `SimplicialObject.copower.constHom.{homEquiv,uliftEquiv}`, each with `{comp,precomp,restrict}`, and matching `copower.truncation.constHom` and `Truncated.copower.constHom` APIs | ✅ (Prop proof debt) | thin full, restricted, and genuinely truncated specializations of the equal- and cross-universe category-generic constant-source tensor-Hom equivalences |
| `SimplicialObject/Copower/Coskeleton.lean` | `SimplicialObject.copower.truncation.rightKanHomEquiv`, `rightKanHomEquiv.precomp`, `copower.coskeleton.{homEquiv,homEquiv.precomp}` | ✅ (lightweight check; Prop proof debt) | cross-universe, fixed-test-object Hom equivalences first for an arbitrary right Kan presentation and then for one chosen objectwise coskeleton; only the two displayed copowers are required |
| `SimplicialObject/Copower/Associativity.lean` | `SimplicialObject.HasConstCopowers.tensor` and the `Functor.indexedCoprod.tensorIso` specialization check | ✅ (lightweight check) | thin simplicial specialization over the category-generic Fubini owner, with the mixed constant-copower constructor kept explicit to avoid instance diamonds |
| `SimplicialSet/DeltaOne/Order.lean` | `SSet.deltaOne.{max,min}` | ✅ (lightweight check; Prop proof debt) | pointwise lattice maps on interval simplices, with endpoint identities expressed through the shared `DeltaOne.Endpoint` owner |
| `SimplicialObject/Copower/DeltaOne/Endpoint.lean` | `SimplicialObject.copower.deltaOne.{endpointApp,endpointApp.naturality,endpoint,endpoint.app,endpointZero,endpointOne}`, `endpoint.{object.naturality,natTrans,natTrans.app}` | ✅ (lightweight check; Prop proof debt) | thin copower specialization of the shared `SSet.deltaOne.endpoint` owner, with degreewise and object-variable naturality, endpoint natural transformations, and source-facing zero/one aliases |
| `SimplicialObject/Copower/DeltaOne/Homotopy.lean` | `SimplicialObject.copower.deltaOne.Homotopy.{component,toCombinatorial,ofCombinatorial,equiv}` | ✅ (Prop proof debt) | cylinder homotopies and their explicit equivalence with combinatorial simplicial homotopies |
| `SimplicialObject/Copower/DeltaOne/Contraction.lean` | `SimplicialObject.copower.deltaOne.endpoint.{comp_projection,splitMono,isSplitMono,projection_comp,id_homotopic_projection}`, `projection.{splitEpi,isSplitEpi,homotopyEquiv,isHomotopyEquivalence}`, `deltaOne.{max,min}.homotopy` | ⚠️ (static audit; lightweight recheck pending) | symmetric endpoint/projection structure: endpoints are split monos, the projection has a canonical zero-endpoint split epi, and either endpoint supplies a structured cylinder homotopy equivalence without duplicate relation aliases |
| `SimplicialSet/DeltaOne/Endpoint.lean` | `SSet.deltaOne.{const,endpoint,endpoint_apply}`, `SSet.{endpointSubcomplex,endpointInclusion,inl_endpointInclusion,inr_endpointInclusion,endpointInclusion_mono}`, `endpointInclusion.{naturality,range}` | ✅ (lightweight check; concrete subcomplex data clean, Prop proof debt) | the canonical interval endpoint owners and endpoint subcomplex/inclusion `X ⨿ X ⟶ X ⊗ Δ[1]`, its range and summand formulas, monicity interface, and functoriality for lifting arguments |
| `SimplicialObject/Copower/Homotopy.lean` | `SimplicialObject.copower.indexHom.homotopy` and its tagged component laws | ⚠️ (static audit; lightweight recheck pending) | functorial transport of simplicial-set homotopies through copower reindexing, grouped under the inducing index morphism |
| `Cech/Nerve/Augmentation.lean` | `SimplicialObject.Augmented.Cech.{app,left,lift}`, `Augmented.Cech.unit.{eq_lift,naturality,left_app,right,comp_augmentation}`, `Augmentation.toAugmented.hasCechNerve`, `Augmentation.Cech.{zeroSimplex,hom,hom_eq_bundled}`, `hom.{app,app_π,app_zero_π,comp_augmentation}` | ✅ (lightweight check) | the bundled fixed-arrow factorization and its global adjunction-unit specialization; the raw fixed-augmentation entry uses the reusable zero-simplex classifier, automatically transports its single Čech-limit instance to the bundled form, and is identified with that owner by `hom_eq_bundled` |
| `Cech/Nerve/Projection.lean` | `Arrow.cechNerve.{π,base,π_arrow,map_π,map_base,lift,lift_π,lift_base,hom_ext}`, `Arrow.mapCechNerve.{app_π,app_base}` | ✅ (`π`, `base`, and `lift` data clean; Prop proof debt) | fixed-arrow wide-pullback coordinates, simplex reindexing, the degreewise universal property, and arrow-variable naturality without exposing the dependent family of chosen limits |
| `Cech/Nerve/LowDegree.lean` | `Arrow.cechNerve.{degreeZero,degreeOne}` | ⚠️ (static review; lightweight check pending) | canonical degree-zero identification, the degree-one pullback cone and explicit `IsLimit`, optional chosen-pullback comparison, symmetric forward/inverse face-projection formulas, and the diagonal; no `HasPullback` instance is synthesized from Čech availability |
| `Cech/Conerve/Coprojection.lean` | `Arrow.cechConerve.{ι,head,arrow_ι,ι_map,head_map,desc,ι_desc,head_desc,hom_ext}`, `Arrow.mapCechConerve.{app_ι,app_head}` | ✅ (`ι`, `head`, and `desc` data clean; Prop proof debt) | the dual fixed-arrow wide-pushout coordinates and universal property; split retractions and opposite comparisons consume this owner rather than spelling out raw wide-pushout parameters |
| `Cech/Conerve/LowDegree.lean` | `Arrow.cechConerve.{degreeZero,degreeOne}` | ⚠️ (static review; lightweight check pending) | strict dual low-degree API: the degree-zero identification, degree-one pushout cocone and explicit `IsColimit`, optional chosen-pushout comparison, symmetric forward/inverse coface-coprojection formulas, and the codiagonal, again without a global instance bridge |
| `Cech/Nerve/Coskeletal.lean` | `Arrow.cechNerve.{CompatibleZeroSimplex,CompatibleZeroSimplex.toAugmentation,zeroSimplex.{presheaf,functor,lift,homEquiv,representableBy,yonedaIso,yonedaIso_app},truncation.{map_bijective,homEquiv,homEquiv.{apply,symm_apply}}}`, `zeroSimplex.lift.component.{base,π}` | ⚠️ (static audit; lightweight recheck pending) | degree-zero data functorial in both the source simplicial object and target arrow, its augmentation bridge, explicit reconstruction with projection formulas, representability, uniform Yoneda classification with component reduction, and source-faithful `1`-coskeletality with a symmetric truncation classifier |
| `CosimplicialObject/Cotensor/{Base,Object,Index,Bifunctor}.lean`; aggregate `Cotensor.lean` | `CosimplicialObject.{HasCotensor,HasCotensorsOf,HasCotensors,HasCotensors.OfIndex,cotensor}`, `HasCotensors.{ofProducts,OfIndex.ofProducts}`, `cotensor.{hom,indexHom,functor,indexFunctor,ofIndex,bifunctor}`, generic `indexedProd.op.HomFamily.{homEquiv,representableBy}` | ⚠️ (semantic split; base lightweight check passed, downstream recheck pending) | `Base` owns existence, degreewise construction, projections, and extensionality; `Object` owns coefficient-variable maps; `Index` owns contravariant reindexing; `Bifunctor` packages the unrestricted two-variable action, while the old path is a compatibility facade |
| `CosimplicialObject/Evaluation.lean` | `CosimplicialObject.{hasZeroMorphisms,preadditive,evaluation,evaluation_obj,evaluation_map}`, `evaluation.{preservesZeroMorphisms,additive}` | ✅ (lightweight check; concrete instances and functor clean, Prop proof debt) | canonical pointwise algebra and evaluation across Mathlib's opaque cosimplicial-object boundary, including zero morphisms, the pointwise preadditive structure, and the preservation API needed by additive and exactness consumers |
| `CosimplicialObject/Abelian.lean` | `CosimplicialObject.{abelian,exact_iff_forall_app}` | ✅ (lightweight check; concrete instance clean, Prop proof debt) | canonical abelian instance and a pointwise exactness detector stated on the public cosimplicial evaluation owner rather than by unfolding the opaque functor wrapper |
| `CosimplicialObject/Augmented/Composition/{Pointwise,Whiskering}.lean`; aggregate `Composition.lean` | `CosimplicialObject.Augmented.{Pointwise.{obj,map,component,hom},pointwise,pointwiseFunctor,whiskeringLeft,whiskeringRight,precompose,postcompose}`, `precompose.{point,map}`, `postcompose.{point,map}` | ⚠️ (semantic split; lightweight check pending) | `Pointwise` owns component-first evaluation and functoriality; `Whiskering` adds two-sided composition, coaugmentation formulas, and normalized functor-variable maps, so contractions requiring only evaluation avoid whiskering infrastructure |
| `CosimplicialObject/Augmented/ExtraCodegeneracy.lean` | `Augmented.ExtraCodegeneracy`, `ExtraCodegeneracy.{map,app,ofIso,retraction,map_retraction,app_retraction,ofIso_retraction,hom_comp_retraction,splitMono}` | ⚠️ (static audit; lightweight check pending) | the zeroth-coface convention, with successor-indexed relations, concrete functorial/pointwise/isomorphism transport, and a canonical retraction and split monomorphism independent of monads or adjunctions |
| `CosimplicialObject/Augmented/ExtraCodegeneracy/Homotopy.lean` | `ExtraCodegeneracy.{hom_comp_retraction.homotopic_id,retraction_comp_hom.homotopic_id,homotopyEquiv,homotopyEquiv.{hom,inv},isHomotopyEquivalence}` | ⚠️ (static audit; lightweight check pending) | product-free contraction and structured homotopy equivalence for the zeroth-coface convention, separated from its algebraic data |
| `CosimplicialObject/Augmented/LastExtraCodegeneracy.lean` | `Augmented.LastExtraCodegeneracy`, `LastExtraCodegeneracy.{map,app,ofIso,retraction,map_retraction,app_retraction,ofIso_retraction,hom_comp_retraction,splitMono}` | ⚠️ (generic owner expanded; lightweight check pending) | the final-coface convention, with `Fin.last`/`Fin.castSucc` relations, concrete functorial/pointwise/isomorphism transport, and a canonical retraction and split monomorphism independent of adjunctions |
| `CosimplicialObject/Augmented/LastExtraCodegeneracy/Homotopy.lean` | `LastExtraCodegeneracy.{hom_comp_retraction.homotopic_id,retraction_comp_hom.homotopic_id,homotopyEquiv,homotopyEquiv.{hom,inv},isHomotopyEquivalence}` | ⚠️ (generic owner extracted; lightweight check pending) | product-free contraction and structured homotopy equivalence separated from the underlying extra-codegeneracy data |
| `SimplicialObject/Copower/Projection.lean` | `SimplicialObject.copower.{projectionApp,projectionApp.naturality,projection,projection_app}`, `projection.natTrans.app`, `indexFunctor.projection.app`, `ofIndex.projection.app` | ⚠️ (static audit after component-API completion; lightweight recheck pending) | component-first augmentation/projection, naturality in both variables, direct reductions of all three bundled projection layers, and injection computation API |
| `SimplicialObject/Copower/StdSimplex.lean` | `copower.stdSimplex.homEquiv.{apply,symm_apply,symm_apply_ι,comp,precomp}`, `Truncated.copower.stdSimplex.homEquiv.{apply,symm_apply,symm_apply_ι,comp,precomp}`, `copower.truncation.stdSimplex.homEquiv.{apply,symm_apply,symm_apply_ι,comp,precomp}`, and `copower.zeroSimplex.{sectionHomApp,sectionHomApp.naturality,sectionHom,sectionHom_app,iso.{naturality,inv_naturality}}` | ⚠️ (static audit; lightweight check pending) | full, truncated, and restriction-form standard-simplex copowers expose both forward and inverse Yoneda coordinates plus variance laws, while the zero-simplex section remains component-first with symmetric naturality |
| `SimplicialObject/Copower/Corepresentable.lean` | generic `Functor.indexedCoprod.HomFamily` specialization checks | ⚠️ (static audit; lightweight recheck pending) | simplicial recall leaf with no duplicate owner or compatibility aliases, using the generic cross-reference attribute directly |
| `SimplicialSet/Objwise.lean` | `SSet.{Finite.objFinite,ObjFinite.tensor,Nonempty.obj,Nonempty.objNonempty,Nonempty.tensor}` | ✅ (lightweight check; Prop proof debt only) | generic objectwise finite/nonempty bridges and tensor closure, owned independently of copowers so any simplicial-set consumer can reuse them |
| `SimplicialObject/Copower/Finiteness.lean` | `SSet.{degreewiseFiniteNonempty,DegreewiseFiniteNonempty}`, `SimplicialObject.HasCopowers.{ofFiniteNonempty,OfIndex.degreewiseFiniteNonempty}` | ✅ (lightweight check; concrete copower instances clean) | exact degreewise finite/nonempty copower route; the global instances construct every degreewise coproduct directly from finite nonempty binary coproducts, while tensor closure comes from the generic simplicial-set owner |
| `SimplicialObject/Augmentation.lean` | `SimplicialObject.Augmentation.{toAugmented,equiv}` | ✅ (Prop proof debt) | transparent bundling into `Augmented`, plus layered `Compatible`, `Compatible.map_eq`, `zeroSimplex`, `ofZeroSimplex`, and equivalence/computation API |
| `SimplicialObject/Augmented/Composition/{Pointwise,Whiskering,Interchange}.lean`; aggregate `Composition.lean` | `SimplicialObject.Augmented.{Pointwise.{obj,map,component,hom},pointwise,pointwiseFunctor,whiskeringLeft,whiskeringRight,precompose,postcompose,whisker}`, `whisker.interchange.{leftRight,rightLeft}` | ⚠️ (semantic split; lightweight recheck pending) | `Pointwise` and `Whiskering` are independent leaves, while `Interchange` depends only on `Whiskering`; downstream contractions, construction formulas, and interchange comparisons can import exactly the layer they use |
| `SimplicialObject/Homotopy.lean` | `SimplicialObject.{Homotopy,DirectedHomotopy,Homotopic}`, `Homotopy.{cast,precompPostcomp}` and component formulas | ⚠️ (static audit; lightweight check pending) | concrete homotopies, endpoint transport, two-sided composition with degree-correct components, directed existence, and equivalence closure; canonical Mathlib operations are tagged directly rather than wrapped |
| `SimplicialObject/Homotopy/Products.lean` | `Homotopy.{piMapComponent,piMap}`, `DirectedHomotopy.piMap`, `Homotopic.piMap` | ✅ (lightweight check; concrete homotopy data with Prop proof debt) | endpoint-minimal arbitrary products of directed homotopies and finite products of zigzag homotopies, using only the two displayed pointwise product families |
| `SimplicialObject/Homotopy/Coproducts.lean` | `Homotopy.{sigmaMapComponent,sigmaMap}`, `DirectedHomotopy.sigmaMap`, `Homotopic.sigmaMap` | ✅ (lightweight check; concrete homotopy data with Prop proof debt) | endpoint-minimal arbitrary coproducts of directed homotopies and finite coproducts of zigzag homotopies, symmetric with the product owner |
| `SimplicialObject/Homotopy/AlternatingFace.lean` | `homotopyRel.alternatingFace.isMappedBy`, `Homotopic.alternatingFace`, `Homotopy.toChainHomotopy.hom_eq_alternating_sum` | ✅ (lightweight check; Prop proof debt) | zigzag simplicial homotopies induce alternating-face chain homotopies, with the relation-map instance owned at the homotopy layer |
| `SimplicialObject/Homotopy/NormalizedMoore.lean` | `homotopyRel.normalizedMoore.isMappedBy`, `Homotopy.normalizedMoore`, `AlgebraicTopology.normalizedMooreComplex.map_eq_factorization` | ✅ (lightweight check; concrete homotopy data with Prop proof debt) | explicit normalized-Moore transport, component formula, zigzag action, and a lower-camel canonical factorization bridge alongside the source-facing relation-map instance |
| `SimplicialObject/DoldKan/Homotopy.lean` | `Homotopy.normalizedMoore.{surjective,exists_eq}` | ✅ (Prop proof debt) | Dold--Kan fullness for the normalized-Moore homotopy comparison, with canonical surjectivity and a source-oriented preimage form |
| `DoldKan/Equivalence.lean` | `CategoryTheory.Abelian.DoldKan.N.isEquivalence` | ✅ (lightweight check; concrete instance clean) | minimal normalized-Moore equivalence leaf, usable by reflection and transport APIs without importing exact-functor infrastructure |
| `DoldKan/Exact.lean` | `CategoryTheory.Abelian.DoldKan.N.exactFunctor` | ✅ (lightweight check; bundled data clean) | exactness derived from the canonical equivalence, with the bundled exact functor as the sole owner and unbundled exactness exposed by its standard `.property` projection |
| `DoldKan/AlternatingFaceMapComplex.lean` | `AlgebraicTopology.alternatingFaceMapComplex.{evalIso,preservesLimitsOfShape,preservesColimitsOfShape,preservesFiniteLimits,preservesFiniteColimits,exactFunctor}` | ✅ (lightweight check; Prop proof debt only in preservation) | axiom-clean degreewise evaluation bridge, shape-generic limit and colimit preservation, one-sided finite specializations, and the alternating-face construction packaged canonically as an exact functor when both finite sides exist |
| `DoldKan/HomotopyEquivalence.lean` | `AlgebraicTopology.DoldKan.mooreEquiv` | ✅ (lightweight check; canonical data owner) | short ReasLib owner for Mathlib's normalized-Moore/alternating-face homotopy equivalence; the historical long Mathlib spelling is isolated behind this semantic namespace |
| `DoldKan/Gamma/DegreewiseSplit.lean` | `ShortComplex.DegreewiseSplitting.mapΓ₀.{retraction,section_,mapΓ₀,shortExactApp,shortExact}` | ⚠️ (static audit; lightweight recheck pending) | explicit pointwise retraction/section data obtained by applying `Γ₀` to a degreewise split short complex, with symmetric splitting laws and short-exactness consequences |
| `SimplicialObject/HomotopyEquiv.lean` | `SimplicialObject.{HomotopyEquiv,homotopyEquivalences,IsHomotopyEquivalence}` | ✅ (lightweight check) | thin specialization of `HomRel.{Equiv,equivalences}` to simplicial homotopy; generic `map`/`refl`/`symm`/`trans`/`ofIso` operations remain at the relation-level owner, while the leaf adds source-facing witness criteria |
| `SimplicialObject/HomotopyEquiv/Products.lean` | `HomotopyEquiv.piObj.{hom_inv_id,inv_hom_id,hom,inv}`, `homotopyEquivalences.piMap`, `homotopyEquivalences.products.{ofFiniteShape,finite}` | ⚠️ (static audit after namespace normalization; lightweight check pending) | finite product closure at structured, property, fixed-shape, and canonical finite-limit instance layers |
| `SimplicialObject/HomotopyEquiv/Coproducts.lean` | `HomotopyEquiv.sigmaObj.{hom_inv_id,inv_hom_id,hom,inv}`, `homotopyEquivalences.sigmaMap`, `homotopyEquivalences.coproducts.{ofFiniteShape,finite}` | ⚠️ (static audit after namespace normalization; lightweight check pending) | finite coproduct closure at structured, property, fixed-shape, and canonical finite-colimit instance layers, symmetric with products |
| `SimplicialObject/HomotopyEquiv/Functor.lean` | `HomotopyEquiv.{whiskerRight,app}`, `IsHomotopyEquivalence.{whiskerRight,app}` | ✅ (lightweight check) | functorial and objectwise transport, with public `flip.obj` targets and `NatTrans.flipApp` computation formulas |
| `SimplicialObject/HomotopyCategory/Equiv.lean` | `HomotopyCategory.{isoOfEquiv,equivOfIso}`, `isoOfEquiv.{hom,inv}`, `equivOfIso.{hom_map,inv_map,isoOfEquiv}`, `quotient.isIso_map_iff` | ✅ (lightweight check) | narrow quotient bridge reusing `HomRel.Equiv.{toIso,ofQuotientIso}` directly, with specifications grouped below their data owners rather than flat conversion names |
| `SimplicialObject/HomotopyEquiv/AlternatingFace.lean` | `HomotopyEquiv.alternatingFace`, `alternatingFace.{hom,inv,isHomotopyEquivalence}`, `homotopyEquivalences.alternatingFace`, `IsHomotopyEquivalence.alternatingFace` | ✅ (lightweight check; concrete equivalence data with Prop proof debt) | structured, functor-level, and pointwise preservation by alternating faces; the structured image retains the chosen inverse through `HomRel.Equiv.map` |
| `SimplicialObject/HomotopyEquiv/NormalizedMoore.lean` | `HomotopyEquiv.normalizedMoore`, `normalizedMoore.{hom,inv,isHomotopyEquivalence}`, `homotopyEquivalences.normalizedMoore`, `IsHomotopyEquivalence.normalizedMoore` | ✅ (lightweight check; concrete equivalence data with Prop proof debt) | structured, functor-level, and pointwise preservation by normalization, retaining both mapped morphisms rather than only their property |
| `SimplicialObject/HomotopyEquiv/QuasiIso.lean` | `homotopyEquivalences.{alternatingFace,normalizedMoore}.le_quasiIso`, `HomotopyEquiv.{alternatingFace,normalizedMoore}.quasiIso`, `IsHomotopyEquivalence.{alternatingFace,normalizedMoore}.quasiIso` | ✅ (Prop proof debt) | symmetric property, structured-instance, and pointwise quasi-isomorphism APIs; alternating faces require only a preadditive category with homology, while normalization retains the abelian hypothesis |
| `SimplicialSet/TrivialKanFibration/HomotopyEquiv.lean` | `SSet.modelCategoryQuillen.I.rlp.{splitEpi,sectionMap,sectionMap_comp,cylinderSq,homotopyEquiv.{hom_inv_id,inv_hom_id,hom,inv},le_homotopyEquivalences,isHomotopyEquivalence}` | ✅ (lightweight check; Prop proof debt) | constructs an axiom-clean chosen splitting and a structured homotopy equivalence from an explicit RLP witness, exposes both map projections, and then exposes property-level consequences |
| `SimplicialObject/DoldKan/UnderlyingHomotopyEquivalence.lean` | `AddCommGrp.underlying.{homotopyEquivalences,homotopyEquivalences_iff}`, `homotopyEquivalences.{alternatingFace,normalizedMoore}.le_quasiIso` | ✅ (lightweight check; concrete property clean, Prop proof debt) | the additive-group specialization of the generic underlying detector and its symmetric Dold--Kan quasi-isomorphism consequences |
| `SimplicialObject/DoldKan/UnderlyingHomotopyEquivalence/Functor.lean` | `AddCommGrp.underlying.homotopyEquivalences.{alternatingFace,normalizedMoore}.inverseImage_le_quasiIso` | ✅ (lightweight check; Prop proof debt) | transport through any additive, homology-preserving, isomorphism-reflecting functor to additive groups, stated as inverse-image property inclusions |
| `SimplicialObject/DoldKan/UnderlyingHomotopyEquivalence/ModuleCat.lean` | `ModuleCat.underlying.{homotopyEquivalences,homotopyEquivalences_iff}`, `homotopyEquivalences.{alternatingFace,normalizedMoore}.le_quasiIso` | ✅ (lightweight check; concrete property clean, Prop proof debt) | universe-polymorphic module specialization with no resolution dependency and symmetric alternating/normalized consequences |
| `SimplicialObject/Augmented/AlternatingFace.lean` | `AlternatingFaceMapComplex.{map_hom_comp_ε_const,const_ε_quasiIso,quasiIso_ε,quasiIso_ε_functorCategory,quasiIso_ε_of_homotopyEquivalence,quasiIso_ε_functorCategory_of_homotopyEquivalence,quasiIso_ε_of_inverseImage,quasiIso_ε_functorCategory_of_inverseImage}`, `Augmented.ExtraDegeneracy.quasiIso_ε` | ✅ (lightweight check; Prop proof debt) | generic factorization of the alternating-face augmentation and a symmetric objectwise/functor-category matrix for direct quasi-isomorphisms, homotopy equivalences, and arbitrary additive detectors, plus the extra-degeneracy specialization |
| `SimplicialObject/Augmented/AlternatingFace/ModuleCat.lean` | `AlternatingFaceMapComplex.ModuleCat.{quasiIso_ε_of_underlying,quasiIso_ε_functorCategory_of_underlying}` | ✅ (lightweight check; Prop proof debt) | thin objectwise and functor-category module specializations consuming the shared underlying-homotopy property |
| `SimplicialObject/Underlying/KanFibration.lean` | `SimplicialObject.Underlying.{fibrations,fibrations_iff,fibrations_comp}` | ✅ (lightweight check; concrete property clean, Prop proof debt) | category-generic inverse-image Kan-fibration property for any functor to types, with membership and composite-detector specifications |
| `SimplicialObject/Underlying/Surjective.lean` | `SimplicialObject.Underlying.{surjections,surjections_iff,surjections_comp,epi_iff_surjective}`, `surjections.eq_epimorphisms` | ✅ (lightweight check; concrete property clean, Prop proof debt) | category-generic degreewise-surjection detector, its composite-detector formula, and its comparison with functor-category epimorphisms under the standard faithful/preserves-epi/pushout assumptions |
| `SimplicialObject/Underlying/HomotopyEquivalence.lean` | `SimplicialObject.Underlying.{homotopyEquivalences,homotopyEquivalences_iff,homotopyEquivalences_comp}` | ✅ (lightweight check; concrete property clean, Prop proof debt) | category-generic inverse-image homotopy-equivalence property for any functor to types, with membership and composite-detector specifications |
| `SimplicialObject/Underlying/TrivialKanFibration.lean` | `SimplicialObject.Underlying.{trivialKanFibrations,trivialKanFibrations_iff,trivialKanFibrations_comp,trivialKanFibrations.le_fibrations}` | ✅ (lightweight check; concrete property clean, Prop proof debt) | category-generic inverse-image boundary-RLP property with membership, detector-composition, and underlying Kan-fibration comparison APIs |
| `SimplicialSet/KanFibration.lean` | `SSet.modelCategoryQuillen.fibration.baseChange` | ✅ (lightweight check; Prop proof debt) | the canonical bridge installing generic RLP base-change stability at the simplicial-set `Fibration` layer |
| `SimplicialSet/KanFibration/Limits.lean` | `SSet.modelCategoryQuillen.fibration.{limitProjection,piMap}` | ✅ (lightweight check; Prop proof debt) | arbitrary-stage inverse-sequence projection and product instances, specialized from the shape-generic RLP APIs without burdening the base-change leaf with their imports |
| `SimplicialObject/Grp/KanFibration.lean` | `{Grp,AddGrp,CommGrp,AddCommGrp}.underlying.{kanComplex,epi_iff_surjective,epimorphisms_le_fibrations,fibration}`, with each `fibration.of_surjective` companion | ✅ (lightweight check; Prop proof debt) | symmetric multiplicative/additive group matrix containing only genuine group-theoretic Kan facts and canonical instances; detector properties are referenced directly from `Underlying` without specialization aliases |
| `SimplicialObject/DoldKan/TrivialKanFibration.lean` | `AlgebraicTopology.normalizedMooreComplex.{quasiIso_eq_alternatingFace,map.quasiIso_iff_alternatingFace,kernel.acyclic_of_epi}` with its `.explicit` companion, plus the source-facing `AddCommGrp.underlying.trivialKanFibrations` APIs | ✅ (lightweight check; Prop proof debt) | equality of the two pulled-back quasi-isomorphism properties and direct criteria landing in the generic `Underlying.trivialKanFibrations` owner, with one lower-camel canonical namespace and no duplicate `NormalizedMooreComplex` alias layer |
| `DoldKan/DegenerateSubobject.lean` | `DoldKan.degenerateSubobject.{zero,add_one,Index,Index.{target,hom,degree_lt},summand,source.{map,functor},desc.{ι,naturality,natTrans},image,eq_image}` | ✅ (lightweight check; concrete data and Prop proof debt) | degreewise degeneracy subobjects and their functorial categorical realization over arbitrary `Δ` as images of finite coproducts indexed by proper epimorphisms; the indexed maps and summand formula form a tagged downstream interface |
| `DoldKan/QInftyImage.lean` | `DoldKan.QInfty.{natTrans,image,toImage,fromImage,imageFunctor,degreeSubobject,degreeProjection}`, `QInfty.{toImage,fromImage}.{natTrans,splitEpi,splitMono}` | ✅ (canonical image data clean; Prop law debt) | standalone canonical owner for the chain-level and degreewise images of the complementary projector, directly importable without the finite-span degenerate model |
| `DoldKan/QInftyImage/Evaluation.lean` | `DoldKan.QInfty.{evalImageIso,degreeIso}`, `degreeIso.{hom_comp_arrow,toImage_f_comp_hom,inv_comp_fromImage_f,degreeProjection_comp_inv}` | ✅ (lightweight check; concrete comparison data clean) | canonical evaluation/image-preservation bridge under finite limits, finite colimits, chain images, and `StrongEpiCategory`; symmetric inclusion/projection formulas remain independently importable without the finite-supremum degenerate model |
| `DoldKan/DegenerateComplex/{Differential,Map,Projection,Comparison}.lean`; aggregate `DegenerateComplex.lean` | `DoldKan.degenerateComplex.{d,degenerateComplex,ι,map,functor,π}`, `DoldKan.QInfty.{degreeSubobject_eq,imageComparison.{hom,inv,iso,degreeObject_eq,evalIso,evalIso.eq_degreeIso,natTrans,natInv,natIso}}` | ✅ (DAG and source checks refreshed; Prop proof debt) | `Differential` owns the degreewise differential, complex, and inclusion. `Map` constructs functorial maps solely through target-subobject factorization and owns inclusion naturality, without a `Q∞` dependency. `Projection` then adds the `Q∞` factor, projection naturality, and split instances. `Comparison` owns the representation-independent image comparison and its coordinates. The aggregate preserves the historical import path, while `QInftyImage/Evaluation` remains independently reusable. |
| `DoldKan/DegenerateImages.lean` | `DoldKan.degenerateSimplex.{generators,span}` | ✅ (Prop proof debt) | concrete `AddCommGrpCat` generator/span specialization and its underlying-range bridge to the categorical degenerate-subobject owner |
| `DoldKan/Normalized.lean` | `projectionToMooreComplex`, `projectionToMooreComplex_app`, `normalizedMooreComplex.{inclusion_comp_projection,inclusion.{splitMono,appSplitMono,isSplitMono,appIsSplitMono},projection.{splitEpi,appSplitEpi,isSplitEpi,appIsSplitEpi}}` | ✅ (lightweight check; Prop proof debt) | packages Mathlib's normalized projector together with the natural retract and its component-level bridge; functor-level constructors expose the coefficient category, while component APIs infer it from the simplicial object instead of forcing a redundant parameter |
| `DoldKan/DegenerateDecomposition/{Canonical,Degreewise,Comparison}.lean`; facade `DegenerateDecomposition.lean` | canonical `DoldKan.QInfty.decomposition.{hom,inv,hom_comp_inv,inv_comp_hom,hom_eq,inv_eq,coordinates,projector_sum,toSummand,fromSummand,natIso,evalIso}`; degreewise `DoldKan.degenerateComplex.decomposition.{hom,inv,hom_comp_inv,inv_comp_hom,hom_eq,inv_eq,inclusion_comp_hom,hom_comp_fst,hom_comp_snd,inl_comp_inv,inr_comp_inv,degenerate.ι.{comp_hom,comp_projection},inclusion.comp_degenerateProjection,projector_sum,toSummand,fromSummand,natIso,evalIso}`; comparison `DoldKan.QInfty.decomposition.{degenerateIso,degenerateIso.eval}` and `DoldKan.degenerateComplex.decomposition.{eq_canonical,natIso.eq_canonical,natIso.app_eq_canonical}` | ✅ (source checks refreshed) | `Canonical` owns only the normalized-plus-projector-image decomposition, `Degreewise` owns the explicit `D[U]` presentation and its orthogonality/projector API, and `Comparison` identifies the two summands. The objectwise bridges explicitly account for evaluation of functor-category biproducts; the old facade preserves the historical import path |
| `SimplicialObject/DoldKan/LowerFace.lean` | `DoldKan.N.lowerFace.{equivalence,isEquivalence,exactFunctor,obj_X,map_f,obj_d}`, `normalizedMoore.lowerFace.{subobject,lastFace}` | ✅ (lightweight check; Prop proof debt) | raw/reflection-transported lower-face Dold--Kan owner: concrete lower-face subobjects, last-face differential, equivalence, and exact-functor bridges; it is not the source-signed chain convention |
| `SimplicialObject/DoldKan/LowerFace/{Signed,Decomposition,Acyclic}.lean`; aggregate `DoldKan.lean` | `normalizedMooreComplex.lowerFace.{d,sign,sign_smul,potential,potential_isPotential,rescaleFunctor,obj_X,map_f,obj_d_eq,obj_d,rawNatIso,rawIso,rawIso.hom_f,rawIso.inv_f,exactFunctor,inclusion,projection}`, `lowerFace.degenerate.{projector,projector_f,projection}`, `lowerFace.degenerate.projection.{app,app.factors,app_arrow,comp_inclusion,naturality,natTrans,splitEpi,isSplitEpi,kernelIso,kernelIso_inv_fac}`, `lowerFace.degenerate.ι.{splitMono,isSplitMono,cokernelIso,cokernelIso_hom_fac}`, `lowerFace.decomposition.{hom,inv,iso,hom_def,inv_def,inclusion_comp_hom,hom_comp_fst,hom_comp_snd,inl_comp_inv,inr_comp_inv,projector_sum,toSummand,fromSummand,natIso,evalIso,bicone,isBilimit,natBicone,natIsBilimit}`, `lowerFace.decomposition.inclusion.comp_degenerateProjection`, `lowerFace.decomposition.degenerate.ι.{comp_hom,comp_projection}`, `inclusion.{splitMono,isSplitMono,cokernelIso,cokernelIso_hom_fac,quasiIso,cokernel_acyclic}`, `projection.{splitEpi,isSplitEpi,kernelIso,kernelIso_inv_fac}` | ✅ (source checks refreshed; Prop proof debt) | `Signed` is the sole Stacks owner for the lower-face complex with differential `(-1)^n d_n`: it is defined directly as the raw lower-face functor followed by the generic central-unit differential rescaling, and its comparison with the raw owner comes from the generic gauge natural isomorphism. `Decomposition` constructs the correct lower complementary projector `1 - pₗιₗ`, factors it through the degreewise degenerate complex, and owns the coordinate/orthogonality and functorial biproduct APIs; the objectwise and natural `BinaryBicone` owners expose standard bilimit data. The four morphism-owned kernel/cokernel comparisons give both summands symmetrically, including the standard quotient by the degenerate subcomplex, so downstream proofs can use universal properties without unpacking the decomposition iso. It never reuses the d₀-oriented `Q∞` projection. `Acyclic` isolates the 019C homological consequences. Mathlib's d₀ normalization remains a separate companion |
| `SimplicialObject/DoldKan/Splitting/{Decomposition,LowerFace,Normalized}.lean`; aggregate `Splitting.lean` | `normalizedMoore.lowerFace.{summand,source,cofan,decomposition,splitting}`, `lowerFace.decomposition.{reindex,reindexIso,inv,iso,isIso}`, `lowerFace.splitting.{isMonic,isSplit,map,functor}`, `normalizedMoore.split.{functor,forgetIso}` | ✅ (lightweight check; Prop proof debt) | generic degreewise lower-face splitting and projection owner used by the source decomposition and Eilenberg--MacLane leaves; `Decomposition` packages its coproduct comparison, `LowerFace` packages functorial monic splitting, and `Normalized` independently exposes Mathlib's d₀ convention |
| `SimplicialObject/DoldKan/LowerFace/Decomposition.lean` (instance bridge) | `normalizedMooreComplex.lowerFace.degenerate.ι.{splitMono,appSplitMono,isSplitMono,appIsSplitMono}` | ✅ (source check; Prop instance bridge) | derives the degenerate inclusion's split-monomorphism API directly from the source-signed complementary projection, so downstream typeclass search does not need a local instance pin |
| `DoldKan/ProjectionHomotopy.lean` | `DoldKan.QInfty.homotopyToZero` | ✅ (lightweight check; concrete data audit clean) | the explicit complement-projector null-homotopy in an arbitrary preadditive category, independent of images and homology |
| `DoldKan/DegenerateContractible.lean` | `DoldKan.QInfty.contraction.{projector,contraction,contractible}`, plus the weak-assumption `DoldKan.degenerateComplex.contraction` facade | ✅ (canonical image data; Prop endpoint debt) | the canonical chain-level image has an explicit restricted projector contraction under strong-epi image hypotheses; the older degreewise retract remains available for the weaker source assumptions |
| `DoldKan/DegenerateAcyclic.lean` | `DoldKan.QInfty.acyclic`, `DoldKan.degenerateComplex.acyclic`, `normalizedMooreComplex.inclusion.{quasiIso,cokernel.acyclic}` | ✅ (lightweight check; Prop proof debt) | Abelian homological consequences for the Mathlib d₀/Q∞ convention, colocated with the canonical `normalizedMooreComplex.inclusion` owner. The source-signed 019C owners are `normalizedMooreComplex.lowerFace.inclusion.{quasiIso,cokernel.acyclic}` in the downstream `SimplicialObject/DoldKan/LowerFace/Acyclic.lean` leaf, while contraction data remains in the preadditive leaf |
| `CosimplicialObject/DoldKan/Opposite.lean` | `DoldKan.alternatingCoface.opposite.{complex,appIso,iso}`, `appIso.{comm,naturality,hom.f,inv.f}` | ✅ (Prop proof debt) | variance bridge from alternating cochains to the unopposite alternating-face model, with degreewise computation API |
| `CosimplicialObject/DoldKan/QImage/{Degenerate,Normalized,Normalized/Evaluation,Split,Comparison,NormalizedComparison,MooreComparison,Equivalence,Exact,Compat}.lean`; facade `QImage.lean` | canonical `DoldKan.degenerate.normalized.{obj,π,π_epi,degenerate_ι_comp_π,desc,π_desc,hom_ext,complement,ι,ι_comp_π,π_comp_ι,ι.natTrans,π.natTrans,map_eq_factorization}`, degreewise quotient bridge `DoldKan.degenerate.normalized.evalCokernelIso`, canonical Moore bridge/equivalence/exact owner `DoldKan.degenerate.normalized.moore.{iso,natIso}`, `DoldKan.degenerate.normalized.equivalence`, `DoldKan.degenerate.normalized.exactFunctor`; source-facing bridges remain `DoldKan.degenerate.comparison.*`, `DoldKan.degenerate.normalized.comparison.*` and are re-exported only by `Compat` | ✅ (assumption split; lightweight checks refreshed) | `Degenerate` exposes objectwise image transport and projector data under only chain-level `HasImages`, while functorial maps/natural transformations add `HasImageMaps`; `Normalized` owns the canonical cokernel quotient and its section/retract API, and `Normalized/Evaluation` exposes the universal evaluation-to-cokernel comparison under the precise preservation hypothesis; `Split` owns image retract laws; `MooreComparison`, `Equivalence`, and `Exact` form the source-independent canonical normalized pipeline; `Comparison`, `NormalizedComparison`, and `Compat` are source-facing compatibility leaves. The facade preserves the historical import path. |
| `CosimplicialObject/DoldKan/Degenerate.lean` | `degenerateCochainComplex.{functor,obj,opposite.{ι,ρ},ι,ρ,ι_comp_ρ,ι.natTrans_comp_ρ}`, objectwise `ι.appSplitMono`/`ρ.appSplitEpi`, and natural `ι.splitMono`/`ρ.splitEpi`; canonical owner is `CosimplicialObject.DoldKan.degenerate.*` | ⚠️ (symmetric retract API; lightweight recheck pending) | source-facing degreewise-span transport remains available for compatibility, with the same objectwise/natural split structures and inference instances as the canonical image owner; new downstream code can import the independent image leaf directly |
| `CosimplicialObject/DoldKan/Normalized/Quotient.lean` | `normalizedCochainComplex.{functor,obj,π,π_epi,degenerate_ι_comp_π,desc,π_desc,hom_ext,complement,ι,π_comp_ι,ι_comp_π,π.naturality,π.natTrans,ι.naturality,ι.natTrans,ι.natTrans_comp_π,ι.appSplitMono,π.appSplitEpi,ι.splitMono,π.splitEpi}` | ✅ (lightweight check; quotient data and split API clean) | source-facing cokernel owner for normalized cochains, with its universal descent, extensionality, epimorphism, complementary projector, canonical inclusion, and objectwise/natural split retracts; no transported Dold--Kan equivalence is imported |
| `CosimplicialObject/DoldKan/Normalized/Moore.lean` | `normalizedMooreCochainComplex.{equivalence,functor,opposite.{ι,π},ι,π,ι.f,π.f,ι.natTrans,π.natTrans,ι_comp_π,ι.appSplitMono,π.appSplitEpi,ι.natTrans_comp_π,ι.splitMono,π.splitEpi}` | ⚠️ (semantic split; lightweight recheck pending) | opposite/unop transport of the normalized Moore retract, including symmetric component (`app*`) and natural-transformation split APIs; it is independent of both quotient presentations and the source-facing degenerate model |
| `CosimplicialObject/DoldKan/Normalized/MooreComparison.lean` | `normalizedMooreCochainComplex.degenerate_ι_comp_π`, `normalizedCochainComplex.comparison.{toQuotient,toMoore,π_comp_toMoore,toQuotient.naturality,toMoore.naturality,hom_comp_inv,inv_comp_hom,iso,natIso}` | ✅ (lightweight check; Moore comparison data clean) | the sole bridge between the transported normalized Moore model and the quotient-defined normalized complex; quotient inclusion/split APIs are owned by `Normalized/Quotient`, so this leaf remains independent of the canonical image quotient and final equivalence |
| `CosimplicialObject/DoldKan/Normalized/Equivalence.lean` | `normalizedCochainComplex.equivalence` | ⚠️ (semantic split; lightweight recheck pending) | the single equivalence owner, layered over `MooreComparison`; downstream users needing only quotient or Moore data avoid this import |
| `CosimplicialObject/DoldKan/Normalized/Comparison.lean` | compatibility `#check` facade for `DoldKan.degenerate.normalized.comparison.*` and `normalizedCochainComplex.comparison.*` | ✅ (lightweight check; no redeclaration) | historical import path only; the source/canonical quotient bridge and canonical section are owned by `QImage/NormalizedComparison`, while the Moore bridge is owned by `Normalized/MooreComparison` |
| `CosimplicialObject/DoldKan/Decomposition/{Normalized,Canonical,Comparison}.lean`; facade `Decomposition.lean` | `normalizedCochainComplex.{decomposition,splitting,inclusion_comp_degenerateProjection,projector_sum,π.quasiIso}`, `DoldKan.degenerate.decomposition.{toAlternating,fromAlternating,iso,splitting,normalized.inclusion_comp_projection,projector_sum}`, `DoldKan.degenerate.comparison.{hom,inv,iso,natIso}` and coordinate/naturality laws | ⚠️ (semantic split; lightweight recheck pending) | `Normalized` owns source-facing biproduct data under preadditive finite-structure assumptions; only its `π.quasiIso` instance is Abelian. Basic quotient retracts live in `Normalized/Quotient`. `Canonical` owns the image-based decomposition at the genuine `HasStrongEpiImages` boundary (with explicit image-map and source-side assumptions for natural sections); only its canonical `π.quasiIso` instance is Abelian. `Comparison` owns the representation-independent bridge. The facade preserves the old import path, while downstream files import the smallest semantic leaf. |
| `CosimplicialObject/DoldKan/AlternatingCofaceMapComplex.lean` | `AlgebraicTopology.alternatingCofaceMapComplex.{evalIso,preservesLimitsOfShape,preservesColimitsOfShape,preservesFiniteLimits,preservesFiniteColimits,exactFunctor}` | ✅ (lightweight check; Prop proof debt only in preservation) | axiom-clean degreewise evaluation bridge, universe-polymorphic shape preservation, one-sided finite specializations, and a lightweight bundled exact-functor owner with no normalized Dold--Kan dependency |
| `CosimplicialObject/DoldKan/Normalized/Exact.lean` | `normalizedCochainComplex.{functor.isEquivalence,exactFunctor}` | ✅ (lightweight check; Prop proof debt only in equivalence laws) | source-facing exact owner for the quotient-defined normalized cochain complex; the canonical image-quotient equivalence/exact owner lives in the independent `QImage/Equivalence.lean` and `QImage/Exact.lean` leaves |
| `CosimplicialObject/DoldKan/Homotopy.lean` | `homotopyRel.{normalizedCochain,degenerate.normalized.isMappedBy}`, `normalizedCochainComplex.map_eq_factorization`, `DeltaOneHomotopy.{normalizedCochain,degenerate.normalized}`, `DeltaOneHomotopic.{normalizedCochain,degenerate.normalized}` | ✅ (lightweight check; concrete homotopy data with Prop proof debt) | transports chosen product-free homotopies through both the source-facing quotient and the canonical image quotient; the relation instance is nested under `degenerate.normalized` to match the canonical Dold--Kan owner, and this leaf no longer imports decomposition comparisons |
| `CosimplicialObject/DoldKan/HomotopyEquiv.lean` | `HomotopyEquiv.{normalizedCochain,degenerate.normalized}`, `homotopyEquivalences.{normalizedCochain,degenerate.normalized}`, `IsHomotopyEquivalence.{normalizedCochain,degenerate.normalized}` | ✅ (lightweight check; concrete equivalence data with Prop proof debt) | structured, functor-level, and pointwise preservation by both normalized models, retaining the chosen product-free homotopy inverse with short layered names |
| `CosimplicialObject/Homotopy/Equiv/QuasiIso.lean` | `homotopyEquivalences.{alternatingCoface,normalizedCochain,degenerate.normalized}.le_quasiIso`, `HomotopyEquiv.{alternatingCoface,normalizedCochain,degenerate.normalized}.quasiIso`, `IsHomotopyEquivalence.{alternatingCoface,normalizedCochain,degenerate.normalized}.quasiIso` | ✅ (Prop proof debt) | symmetric property, structured-instance, and pointwise quasi-isomorphism APIs for alternating cofaces and both normalized quotient presentations |
| `SimplicialObject/DoldKan/Reflects.lean` | `DoldKan.N.lowerFace.app.{mono_of_normalized,epi_of_normalized,isIso_of_normalized}` | ✅ (Prop proof debt) | source-facing lower-face specialization of the generic homological-complex reflection API, with no duplicate canonical-normalization pipeline |
| `SimplicialObject/Split.lean` | `SimplicialObject.{δ.{section_,section_comp,splitEpi,isSplitEpi},σ.{retraction,comp_retraction,splitMono,isSplitMono}}`, with the variance-dual `CosimplicialObject` API | ✅ (lightweight check; Prop proof debt) | four symmetric face/degeneracy interfaces exposing the chosen section or retraction, its identity, the bundled split structure, and the canonical inference instance |
| `SimplicialObject/Splitting.lean` | `Splitting.IndexSet.{rev,rev_fst,rev_e,rev_rev,rev_eqId,revEquiv}`, `SimplicialObject.Splitting.{IsMonic,subobject,isSplit}`, `SimplicialObject.IsSplit`, `Split.{source,source.{map,ι_map,functor},decomposition.{ι,isIso,naturality,natTrans,natIso}}`, `Split.Hom.{app_injective,app_injective_iff,app_surjective,app_surjective_iff,app_bijective,app_bijective_iff}` | ✅ (lightweight check; source/map/decomposition data clean, Prop proof debt in laws) | owns the generic finite-coproduct source and natural decomposition of every chosen split simplicial object, separates arbitrary splitting data from canonical monicity, and detects fixed-degree morphism properties using exactly the summands in degrees `m ≤ n` |
| `SimplicialObject/Truncated/Splitting/Index.lean` | `Truncated.Splitting.IndexSet`, `IndexSet.{degree,map,id,epiComp}` | ⚠️ (semantic split; deterministic data audit) | truncated splitting indices with a semantic `Fin (n + 1)` degree and maps targeting `⦋A.degree⦌ₙ`, rather than exposing raw length proofs |
| `SimplicialObject/Truncated/Splitting/Construction.lean` | `Truncated.Splitting.{summand,cofan',Splitting}`, `Splitting.{cofan,isColimit,φ,hom_ext,desc}` | ⚠️ (semantic split; explicit data audit) | chosen splitting data and its universal computation API, independent of monicity, transport, and bundled categories |
| `SimplicialObject/Truncated/Splitting/{OfIso,Map}.lean` | `Splitting.{ofIso,map}`, their cofan/isColimit owners and projection formulas | ⚠️ (semantic split; explicit data audit) | orthogonal transport of chosen splittings across object isomorphisms and finite-coproduct-preserving functors |
| `SimplicialObject/Truncated/Splitting/Monic.lean` and `Monic/Transport.lean` | `Splitting.{IsMonic,subobject,isSplit,isSplit_of_monic}`, `IsMonic.{ofIso,map}`, `Truncated.IsSplit.{ofIso,iff_of_iso,map}` | ⚠️ (semantic split; Prop proof debt) | canonical monicity and splitness are isolated from arbitrary chosen data, with ordinary proof-form transport plus global instance wrappers |
| `SimplicialObject/Truncated/Split/Category.lean` | `Truncated.Split`, `Split.{mk',Hom,hom_ext}`, category projection formulas, `Split.Hom.cofan_inj` | ⚠️ (semantic split; explicit category data audit) | bundled split truncated objects and their compatible morphisms; category implementation helpers are private and the public surface contains only mathematical projections |
| `SimplicialObject/Truncated/Split/{Functors,Types}.lean`; aggregate `Truncated/Splitting.lean` | `Split.{forget,evalN,cofanInj}`, `Split.Hom.{app_injective_iff,app_surjective_iff,app_bijective_iff}` | ⚠️ (semantic split; lightweight recheck pending) | reusable projection functors and type-valued morphism criteria; the old splitting path is a compatibility facade over independent leaves |
| `SimplicialObject/Truncated/Splitting/Truncation/{FromSimplicial,Restriction}.lean` | ambient `Splitting.{truncation,IsMonic.truncation}`, truncated `Splitting.{trunc,IsMonic.trunc}`, `IsSplit.{truncation,trunc}`, `Splitting.trunc.{id,comp}` | ⚠️ (semantic split; explicit data audit) | chosen splitting restriction is separated into ambient-to-finite and finite-to-lower-level operations, each with ordinary monicity proofs and automatic instance forms |
| `SimplicialObject/Truncated/Split/Truncation/{FromSimplicial,Restriction}.lean`; aggregate `Splitting/Truncation.lean` | `Split.{truncation,trunc}`, `Split.trunc.{forget,evalN,idIso,compIso}`, `Split.truncation.compIso` | ⚠️ (semantic split; explicit data audit) | bundled restriction functors and their coherent comparison isomorphisms; the old truncation path is compatibility-only |
| `SimplicialObject/Truncated/Matching/Degeneracy.lean` | `SimplicialObject.Truncated.matching.FaceFamily.{degeneracy,degeneracy_app,degeneracy_zero}` | ✅ (Prop proof debt) | canonical degeneracy face families and their coordinate formulas |
| `SimplicialObject/Skeleton/Subcomplex.lean` | `SSet.skeleton.{map,functor,ι,isoApp,iso}`, `SSet.skAdj.counit.{mono,range,rangeIso,isoOfRange}` | ✅ (lightweight check; Prop proof debt) | the generated-subcomplex endofunctor and the skeleton-counit specialization of the generic source-range comparison; the canonical `skeleton.isoApp/iso` consumes the known range equality automatically, while `isoOfRange` remains the explicit transport bridge |
| `SimplicialSet/Truncated/SkeletonULift.lean` | `SSet.Truncated.sk.uliftIso`, `SSet.truncation.uliftIso`, `SSet.sk.{uliftIso,uliftHomEquiv,uliftHomEquiv.comp,uliftHomEquiv.precomp}` | ✅ (lightweight check) | choice-free functor-level ULift comparisons and the cross-universe lifted skeleton adjunction, natural in both Hom variables |
| `SimplicialSet/Dimension.lean` | `SSet.EventuallyDegenerate`, `EventuallyDegenerate.{ofBound,ofFinite,ofExists,ofMono,ofEpi,ofIso,iffOfIso}`, `Subcomplex.eventuallyDegenerate`, `eventuallyDegenerate_iff` | ✅ (Prop proof debt) | named eventual-degeneracy property, dimension-bound bridges, and transport API, replacing anonymous `Fact` packages |
| `SimplicialSet/Pushout.lean` | `SSet.evaluation.pushoutIso`, `SSet.pushout.{objFinite,nonempty_of_left,nonempty_of_right,hasDimensionLE,eventuallyDegenerate}`, `SSet.EventuallyDegenerate.pushout` | ✅ (Prop proof debt) | pointwise pushout comparison together with canonical finiteness, nonemptiness, dimension, and eventual-degeneracy closure APIs |
| `SimplicialSet/Skeleton.lean` | `SSet.skeleton.{hasDimensionLT,eventuallyDegenerate}`, `skeleton.succ.{mem_iff,obj_eq_generated,mem_degenerate_of_lt}` | ✅ (Prop proof debt) | generated-subcomplex membership and degeneracy formulas, with canonical dimension and eventual-degeneracy instances |
| `SimplicialSet/Subcomplex/Range.lean` | `SSet.Subcomplex.toRange.{inv.{app,app_naturality},app_hom_inv_id,app_inv_hom_id,hom_inv_id,inv_hom_id,iso,iso_hom,iso_inv}`, `iso.{hom_comp_ι,inv_comp}` | ✅ (lightweight check; concrete inverse data clean, Prop proof debt) | explicit source-range inverse and isomorphism for any monomorphic simplicial map; degreewise choice specifications are directly reusable, while naturality and inverse laws remain proposition-valued obligations |
| `SimplicialSet/Subcomplex/MissingSimplex.lean` | `SSet.Subcomplex.N.{boundaryRangeLE,restrictOfLE,embeddingOfLE,adjoinEmbedding,IsMinDim}`, `restrictOfLE.{toN,injective}`, `IsMinDim.boundaryRangeLE` | ✅ (lightweight check; Prop proof debt only in subtype/embedding laws) | order-theoretic missing-simplex restriction, the concrete choice-free embedding after adjoining a simplex, and the minimal-dimension boundary criterion, independent of pushouts and finiteness |
| `SimplicialSet/Subcomplex/AdjoinSimplex.lean` | `SSet.Subcomplex.N.boundaryMap.comp`, `SSet.Subcomplex.singleSimplex.{Degreewise,Attachment}`, `Degreewise.{spec,nonDegenerate,simplex,boundary,adjoin_eq_top,attachment,isPushout}`, `Attachment.{ofSimplex,adjoin,spec,sourceLE,simplexLE,boundaryMap,sourceMap,simplexMap,boundaryMap_comp,isPushout}` | ✅ (lightweight check; Prop proof debt) | exact degreewise source conditions for adjoining one simplex, their fine-grained translation to the canonical missing-simplex/attachment owner, explicit attachment constructors, and tagged boundary/source/simplex maps with the resulting pushout square |
| `SimplicialSet/Subcomplex/Filtration.lean` | `SSet.Subcomplex.singleSimplex.{Filtration,extensionRel,mem_extensionRel}`, `Filtration.{singleton,cons,head,last,attachment,stage_le_succ,monotone_stage,toRelSeries,inductionOn}`, `RelSeries.inductionLast` | ✅ (lightweight check; Prop proof debt only in laws) | explicit attachment-valued filtrations are the data owner; construction and monotonicity remain free of finite-cardinality imports, while the proposition-valued relation series is only a forgetful bridge |
| `SimplicialSet/Subcomplex/Filtration/Finite.lean` | `SSet.Subcomplex.N.{finite,exists_isMinDim,adjoinCard_lt,isEmpty_iff_eq_top}`, `singleSimplex.{existsFiltration,existsRelSeries}` | ✅ (lightweight check; Prop proof debt) | isolated finite-cardinality induction layer for building a filtration to the top subcomplex, with named minimal-simplex and strict-cardinality-decrease infrastructure instead of proof-local choices and `Fintype` pins |
| `SimplicialObject/Skeleton/Dimension.lean` | `SSet.Truncated.sk.{hasDimensionLE,mem_degenerate_of_lt,eventuallyDegenerate}`, `SSet.sk.{hasDimensionLE,eventuallyDegenerate}` | ✅ (Prop proof debt) | canonical truncated-skeleton dimension owner and low-priority full-skeleton presentation bridges |
| `SimplicialObject/Skeleton/Finiteness.lean` | `SSet.Truncated.sk.objFinite`, `SSet.truncation.objFinite`, `SSet.sk.{objFinite,nonempty}` | ✅ (lightweight check; concrete nonemptiness bridge clean) | degreewise colimit finiteness for truncated skeletons, a named truncation bridge, and low-priority full-skeleton finiteness/nonemptiness instances without local instance reconstruction |
| `SimplicialObject/Skeleton/Copower.lean` | `SimplicialObject.copower.skeleton.{homEquiv,homEquiv.comp,iso,iso.{hom,inv,hom_inv_id,inv_hom_id,unit,counit,object.naturality,index.naturality},object.natIso,object.natIso.app,index.natIso,index.natIso.app}` | ⚠️ (static audit; lightweight recheck pending) | cross-universe skeleton-copower comparison over lifted generic Hom equivalences, with symmetric comparison maps and functor-level natural isomorphisms in both variables whose bundled components reduce directly to the objectwise `iso` |
| `SimplicialObject/InternalHom/Coskeleton.lean` | `internalHom.coskeleton.rightKan.constRestrictionIso`, `internalHom.coskeleton.constRestrictionIso`, `internalHom.coskeleton.degree.{homEquiv,homEquiv.comp,representableBy}`, `degree.zero.{ofRepresentableBy.iso,iso}` | ✅ (lightweight check; Prop proof debt) | an arbitrary simplicial-set index `K` gives a natural constant-restriction comparison, while every degree `q` is the `K = Δ[q]` representability specialization; only the chosen truncated object needs a coskeleton |
| `SimplicialObject/InternalHom/Coskeleton/Finiteness.lean` | `internalHom.coskeleton.degree.ofRepresentableBy.iso` | ✅ (lightweight check; inherited Prop proof debt) | finite-limit and binary-coproduct integration for arbitrary `n`, `q`, and explicit representation; no representing object is selected from the finite representability theorem |
| `SimplicialObject/Skeleton/Generated.lean` | `SimplicialObject.generated.{degree,obj,map,functor,inclusion,ι,degree_isLUB}`, `generated.degree.{map,le_pullback}` | ✅ (lightweight check; Prop proof debt) | bounded-degree generation with explicit degreewise object/map/inclusion data and a least-upper-bound characterization, requiring only images, pullbacks where used, and binary coproducts |
| `SimplicialObject/Skeleton/Counit/Subobject.lean` | `Skeleton.counit.subobjectIso`, `subobjectIso.{hom_arrow,inv_counit}` | ✅ (lightweight check; concrete data audit clean) | category-generic identification of a monomorphic skeleton counit with its represented subobject, requiring no additive structure |
| `SimplicialObject/Skeleton/Generated/Comparison.lean` | `Skeleton.generated.comparison.{subobjectIso,isoApp,iso,iso_app}` and their naturality/ambient-arrow laws | ⚠️ (static audit; lightweight recheck pending) | generic constructors from a supplied counit-subobject equality, with direct bundled-component reduction; no Abelian import leaks into the comparison layer |
| `SimplicialObject/Skeleton/Generated/Abelian.lean` | `Skeleton.counit.{imageSubobject_eq_generated,subobject_eq_generated}`, `Skeleton.generated.{subobjectIso,isoApp,iso}` | ✅ (lightweight check; Prop proof debt only in comparison laws) | canonical Abelian identification of the counit image with bounded-degree generation, together with the concrete objectwise and natural isomorphisms |
| `SimplicialObject/Skeleton/GeneratedIso.lean` | `Skeleton.counit.mono` | ✅ (lightweight check; Prop proof debt) | thin Abelian instance leaf which makes the canonical generated comparisons available to typeclass search without local reinstalls |
| `SimplicialObject/Skeleton/Tower.lean` | `Skeleton.Tower.{step,step_naturality,step_comp_counit,diagram,cocone}`, `Skeleton.{sequence,cocone}` | ✅ (Prop proof debt) | the skeleton tower first as a diagram and cocone in the endofunctor category, with objectwise evaluation retained as a derived specialization |
| `SimplicialObject/Skeleton/Tower/Colimit.lean` | `Skeleton.{evaluation.isEventuallyConstantFrom,evaluation.isColimit,isColimit}`, `Skeleton.Tower.isColimit` | ✅ (lightweight check) | degreewise eventual constancy and both objectwise and functorial colimit witnesses for the skeleton tower |
| `SimplicialObject/Skeleton/Tower/Mono.lean` | `Skeleton.{succMap_mono,Tower.step_mono,sequence.map_mono}` | ⚠️ (static audit; lightweight check pending) | category-generic monomorphism instances for objectwise successor maps, natural tower steps, and every map in an evaluated skeleton sequence; arbitrary transitions use the generic multiplicative-property sequence API |
| `SimplicialObject/Skeleton/Tower/Abelian.lean` | `Skeleton.{succMap_mono,Tower.step_mono,sequence.map_mono}` | ✅ (recall-only specialization) | the Abelian specialization only supplies the source-stage counit monicity; the reusable transition instances remain owned by `Tower/Mono.lean` |
| `SimplicialSet/Splitting.lean` | `SSet.{isSplit,preservesNondegenerate,nonDegenerate.map,splitting.{nonDegenerateEquiv,hom,functor}}`, `splitting.nonDegenerateEquiv.naturality`, `nonDegenerate.map.{id,comp,injective_iff,surjective_iff,bijective_iff}`, `SimplicialObject.Splitting.{inclusion_injective,inclusion_range,inclusion_mem_nonDegenerate,subobject_eq}` | ✅ (lightweight check; concrete equivalence clean, Prop proof debt) | source-faithful existence and degreewise subobject uniqueness for arbitrary splittings, plus a deterministic carrier equivalence from Mathlib's canonical splitting to nondegenerate simplices; downstream maps can use the equivalence and its naturality formula rather than opaque equality transports |
| `SimplicialObject/Skeleton/NormalizedMoore.lean` | upper- and lower-face `generated.normalizedMoore.*.{eq_bot_of_lt,isZero_of_lt}` and `Truncated.sk.normalizedMoore.*.{eq_bot_of_lt,isZero_of_lt}` | ✅ (lightweight check; Prop proof debt) | source-facing lower-face vanishing above the generating/truncation degree, with symmetric Mathlib upper-face companions |
| `SimplicialObject/Copower/Pushout.lean` | `SimplicialObject.copower.pushout.{cocone,desc,isColimit}` | ✅ (Prop proof debt) | explicit copower pushout cocone, descent, and universal property |
| `SimplicialObject/InternalHom/Pushout/IsPullback.lean` | `CategoryTheory.IsPushout.{internalHomOf,internalHom}` | ⚠️ (generalized root statement; lightweight recheck pending) | assumption-minimal preservation theorem for arbitrary representations, with the chosen internal-hom specialization independent of pullback choices and comparison data |
| `SimplicialObject/InternalHom/Pushout/ComparisonOf.lean` | `internalHom.pushout.{comparisonOf,comparisonOf.{inv,iso,isIso}}` | ⚠️ (semantic split; explicit data audit) | concrete comparison and inverse for four arbitrary mapping-object representations; this is the unique data owner for all chosen specializations |
| `SimplicialObject/InternalHom/Pushout/Comparison.lean` | `internalHom.pushout.{comparison,comparison.{inv,iso,isIso}}` | ⚠️ (semantic split; lightweight recheck pending) | thin specialization of `comparisonOf` to canonical `internalHom` objects, without rebuilding the comparison data |
| `SimplicialObject/InternalHom/Pushout/Pullback/Map.lean` | `internalHom.pushout.pullback.{map,map.{fst,snd,id,comp}}` | ⚠️ (semantic split; lightweight recheck pending) | target-variable maps between objectwise pullbacks, independently importable from pushout comparison isomorphisms |
| `SimplicialObject/InternalHom/Pushout/Pullback/Functor.lean` | `internalHom.pushout.pullback.{hasPointwisePullback,functor}`, `pullback.functor.objIso.*` | ⚠️ (semantic split; lightweight recheck pending) | pointwise pullback instances derived from `IsPushout.internalHom` and the resulting target functor with symmetric evaluation coordinates |
| `SimplicialObject/InternalHom/Pushout/Naturality.lean` | `internalHom.pushout.comparison.naturality` | ⚠️ (semantic split; lightweight recheck pending) | objectwise target naturality of the chosen comparison, separated from functor-category assembly |
| `SimplicialObject/InternalHom/Pushout/Natural.lean`; aggregate `InternalHom/Pushout.lean` | `IsPushout.internalHomNat`, `internalHom.pushout.comparison.{natTrans,natInv,natIso}` | ⚠️ (semantic split; lightweight recheck pending) | functor-category pullback theorem and natural comparison isomorphism; the old path is a compatibility facade |
| `SimplicialObject/InternalHom/Pushout/BoundaryCylinder.lean` | `internalHom.boundaryCylinder.isPullback` | ⚠️ (dependency split; lightweight check pending) | standard-simplex boundary-cylinder specialization in its own leaf, so generic internal-hom pushout consumers do not import simplicial boundaries or monoidal structure |
| `SimplicialObject/InternalHom/Representability.lean` | `SimplicialObject.{HasInternalHom,HasInternalHoms,internalHom}`, `internalHom.{presheaf,representableBy,homEquiv}` | ✅ (lightweight check; inherited Prop-valued law proof debt) | assumption-minimal mapping presheaf, representability predicates, chosen representing object, and its universal Hom equivalence |
| `SimplicialObject/InternalHom/{Presheaf/Variance,RepresentableBy/Variance,Variance,Functor/Target,Functor/Index,Bifunctor}.lean`; aggregate `InternalHom.lean` | `internalHom.presheaf.{precomp,postcomp}`, `internalHom.{precompOf,postcompOf,precomp,postcomp,interchange,targetFunctor,indexFunctor,bifunctor}`, `precomp.natTrans`, `postcomp.natTrans` | ⚠️ (semantic split; lightweight check pending) | the DAG separates presheaf variance, choice-free maps between arbitrary representations, chosen representations, each fixed-variable functor, and the final bifunctor; the historical root is only a facade |
| `SimplicialObject/InternalHom/Degreewise.lean` | `SimplicialObject.internalHom.degree.{presheaf,homEquiv,homEquiv.comp,representableBy,representable,isRepresentable}` | ✅ (Prop proof debt) | degreewise representability from only source copowers and standard-simplex constant copowers; tensor existence is derived explicitly through the generic Fubini layer |
| `SimplicialObject/InternalHom/Constant/Restriction.lean` | `internalHom.{constRestriction,constRestriction_eq}`, `constRestriction.{obj,map}` | ✅ (lightweight check; inherited Prop-valued law proof debt) | weak-assumption constant-object restriction and its object, morphism, and global-presheaf comparison API, independent of dimension and limit assumptions |
| `SimplicialObject/InternalHom/Constant.lean` | `internalHom.constRestriction.isRepresentable.of*` | ✅ (Prop proof debt) | countable- and finite-limit representability from the exact `HasConstCopowers` interface; finite nonempty sources over binary coproducts specialize through global instance inference, and the existence theorems are not selector-feeding global instances |
| `SimplicialObject/InternalHom/Zero.lean` | `internalHom.zero.{homEquiv,homEquiv.comp,representableBy,representable}` | ✅ (Prop proof debt) | choice-free restriction of an explicit mapping-object representation to its degree-zero representing object, plus the chosen-representation specialization |
| `SimplicialObject/InternalHom/Finiteness.lean` | `internalHom.presheaf.isRepresentable.of*`, `HasInternalHoms.ofEventuallyDegenerate` | ✅ (Prop proof debt) | finite-limit representability from the exact source-specific `HasCopowers` interface; finite nonempty binary-coproduct specializations and the canonical Prop-valued `HasInternalHoms` instance are supplied by instance inference without choosing public mapping-object data |
| `SimplicialObject/Evaluation/Zero.lean` | `SimplicialObject.{evalZero,evalZero.constHomEquiv,evalZero.constAdj}` | ✅ (lightweight check) | neutral degree-zero evaluation owner and its specialization of the category-generic initial-object evaluation adjunction |
| `SimplicialObject/Truncated/Zero.lean` | `SimplicialObject.Truncated.{evalZero,constZero,zeroUnitApp,zeroUnitApp_app,zeroUnitIso,zeroUnitIso_app,zeroCounitIso,zeroCounitIso_app,zeroEquivalence}`, `evalZero.{truncationIso,truncationIso_app}` | ⚠️ (static audit; lightweight check pending) | the concrete equivalence between zero-truncated simplicial objects and coefficient objects, with bundled component reduction at every isomorphism layer and an objectwise-transparent bridge from truncation followed by zero evaluation to ordinary degree-zero evaluation |
| `SimplicialObject/Truncated/Coskeleton/Zero.lean` | `ZeroCoskeleton.{selfProduct,selfProduct.{obj,map,map_app,map.app_π,map_id,map_comp},lift,zeroProjection,homEquiv,representableBy}`, `cechNerve.{terminalIso,terminalIso.naturality,terminalIso_app}` | ⚠️ (static audit; lightweight recheck pending) | explicit zero-coskeleton self-products, component-first reconstruction maps, an object-specific degree-zero representation below the stronger uniform adjunction, and a transparent component bridge to Mathlib's terminal Čech nerve whose naturality proof is a named glue theorem rather than inline proof data |
| `SimplicialObject/Truncated/Coskeleton/Zero/Comparison.lean` | singular `ZeroCoskeleton.canonical.{homEquiv,homEquiv.{apply,symm_apply},representableBy}` and `selfProduct.coskIso.{hom_apply,inv_apply}`; uniform `canonical.{functor,adj}` and `selfProduct.{functorIso,functorIso_app,coskIso_hom,coskIso_inv,functorIso.{hom_app_counit,inv_app_counit},canonicalHomEquiv,homEquiv_canonical}` with counit/component formulas | ⚠️ (static audit; lightweight check pending) | objectwise identification of the finite-self-product model with one chosen `Truncated.cosk 0` uses only powers of the fixed coefficient object and its singular coskeleton instance; the classifier reduces symmetrically to restriction/counit and universal lift, while category-wide existence is reserved for functor assembly; the former flat counit names remain deprecated bridges |
| `SimplicialSet/StdSimplex.lean` | `SSet.yonedaEquiv_apply`, `SSet.stdSimplex.{zeroObjEquiv.{apply,symm_apply},nonDegenerate.eq_singleton_identity}` | ⚠️ (static audit; lightweight recheck pending) | the standard Mathlib-style Yoneda formula, a transparent two-sided zero-simplex equivalence, and the unique top-dimensional nondegenerate simplex |
| `SimplicialSet/StdSimplexOne.lean` | `SSet.stdSimplex.{objMk₁Equiv,objMk₁Cases}` | ✅ (Prop proof debt) | canonical `Fin (n + 2) ≃ Δ[1]_n` enumeration, inverse computation, and reusable zero-endpoint/one-endpoint/interior elimination with computation rules |
| `SimplicialSet/StdSimplex/Contractible.lean` | `SSet.stdSimplex.{contractionApp,contractionApp.{monotone,naturality_apply,naturality},contraction,contraction.app,homotopyEquiv.{hom,inv}}`, `contraction.{endpointZero,endpointOne,homotopy}`, `homotopy.{hom_inv_id,inv_hom_id}` | ⚠️ (API rename; lightweight recheck pending) | component-first last-vertex contraction, endpoint laws, and a structured contractibility equivalence with explicit forward/inverse projections |
| `SimplicialSet/Truncated/StdSimplex.lean` | `SSet.Truncated.stdSimplex.{simplexMap,objEquiv.{forward,inverse,left_inv,right_inv,naturality},iso.{hom_app,inv_app},homEquiv,homEquiv.{apply,naturality}}` | ⚠️ (static audit; lightweight recheck pending) | component-first truncated standard-simplex maps, explicit two-sided representability coordinates, symmetric natural-iso component formulas, and Yoneda equivalence with evaluation formulas |
| `SimplicialSet/Homotopy/Coskeletal.lean` | `SSet.Homotopy.cylinder.{truncated.{app,app_naturality,hom,hom_app},coskeletal.{hom,truncation_hom}}`, `SSet.Homotopy.coskeletal.ofEqBelow` | ✅ (lightweight check) | component-first truncated/coskeletal cylinder maps, compatibility with truncation, and the low-degree agreement criterion |
| `SimplicialSet/OpenHypercovering/Matching.lean` | `SSet.OpenHypercovering.{Boundary.{Tuple,Compatible},MatchingIndices}` | ✅ (lightweight check; Prop proof debt) | the boundary tuple type and predicate reuse the canonical truncated-simplicial-set matching-tuple owner, alongside filler indices and the two-face equivalence; compatibility is explicit at the low lattice layer and is recovered automatically from a matching filler |
| `SimplicialSet/OpenHypercovering/Intersection.lean` | `SSet.OpenHypercovering.{Intersection,Intersection.CompatibleTuple,PairwiseIntersection}` | ✅ (lightweight check; Prop proof debt) | source-faithful finite-intersection covering only for compatible boundary tuples; an empty matching fiber forces the corresponding compatible intersection to be empty, with explicit no-local-instance bridges and the degree-zero pairwise specialization |
| `SimplicialSet/OpenHypercovering/Definition.lean` | `SSet.{OpenFamily,OpenHypercovering}`, `OpenFamily.{ofFaceDegeneracy,face_le,degeneracy_eq}`, `OpenHypercovering.succ.{iInf_eq_iSup,iInf_eq_iSup_tuple,mem_iInf_iff_exists,mem_iInf_iff_exists_tuple}` | ✅ (lightweight check; concrete data clean, Prop proof debt) | the canonical all-operator family owner has a source-facing constructor from face inclusions and degeneracy equalities; the successor condition is quantified over compatible boundary tuples and has tuple-first bridges, while refinement data and its category are opt-in in `Refinement.lean` |
| `SimplicialSet/OpenHypercovering/ULift.lean` | `OpenFamily.ulift`, `OpenHypercovering.ulift`, `ulift.{simplicialSpace,augmented}` | ✅ (lightweight check; concrete transport data clean, Prop proof debt) | the canonical universe-transport owner for open families and hypercoverings; the `ULift` lift is explicit and reusable, while `TopCat`/descent views are thin consumers rather than a second data model |
| `SimplicialSet/OpenHypercovering/Refinement.lean` | `OpenHypercovering.{Refinement,Refines,Restricts,index,instCategory}`, `Restricts.iff_exists_openAt` | ✅ (lightweight check; concrete refinement maps clean, Prop proof debt) | selected fine-to-coarse simplicial refinements, composition and extensionality, the opt-in raw category, an index functor, and inclusion-based/exact relations with a pointwise restriction specification |
| `SimplicialSet/OpenHypercovering/Properties.lean` | `OpenHypercovering.degreewise` | ✅ (Prop proof debt) | universe-polymorphic degreewise predicates, nonemptiness, basis membership, and finiteness APIs |
| `SimplicialSet/OpenHypercovering/Basis.lean` | `OpenHypercovering.{exists_degreewiseOpensIn,exists_degreewiseFiniteIn,exists_degreewiseFiniteIn_of_compact}` | ✅ (Prop proof debt) | basis-valued and degreewise-finite existence statements at every index universe `max u v` dominating the ambient space, matching the canonical construction followed by `ULift` |
| `SimplicialSet/OpenHypercovering/Restriction.lean` | `OpenHypercovering.restrictToNonempty.{zero_isOpenCover,succ,refinement,restricts,openAt,degreewiseNonempty}` | ✅ (lightweight check; concrete refinement map clean, Prop proof debt) | nonempty-index subfunctor, its selected refinement and exact-restriction bridges, restriction computation, and property transfer |
| `SimplicialSet/OpenHypercovering/TopCat.lean` | `OpenFamily.simplicialSpace.{map,toBase,augmented}`, `OpenHypercovering.ulift.{simplicialSpace,augmented}` | ✅ (lightweight check; Prop proof debt) | disjoint-union simplicial topological space, base-map naturality, and augmentation in `TopCat.{max u v}`; the lifted hypercovering view is obtained only through the canonical `ULift` owner |
| `SimplicialSet/OpenHypercovering/CohomologicalDescent.lean` | `OpenHypercovering.simplicialSpace.descentPredicate`, `OpenHypercovering.ulift.descentPredicate` plus the canonical `Augmented.IsDescentSpectralSequence` recall | ✅ (lightweight check; recall/Prop predicate; no unconditional existence claim) | source-facing Remark 25.11.2 interface with the same independent index-universe boundary, including the lifted-space predicate; spectral-sequence existence remains conditional on later cohomological-descent comparison data |
| `SimplicialObject/Truncated/Adjunction.lean` | `Truncated.{skAdj.{unitInvApp,unitInvApp.naturality,unitInv,unitInv_app,unit_comp_unitInv,unitInv_comp_unit,unitIso},adjointTriple,skToCosk}`, `skToCosk.{app,homEquiv.symm_app,eq_leftToRight}`, `cosk.{isRightAdjoint,hasPullback}` | ⚠️ (static audit after inverse-unit refactor; lightweight recheck pending) | the reusable `sk ⊣ truncation ⊣ cosk` owner and canonical outer-functor comparison; the unit is taken directly from the left-Kan-extension adjunction and its inverse is exposed component-first, so `unitIso` requires no coskeleton, while ordinary coskeleton existence first enters `skToCosk` and `adjointTriple` |
| `SimplicialObject/Truncated/Single/Object.lean` | `Truncated.{concentrated,concentrated.{obj_eq,map_eq,obj_top},top}` | ⚠️ (semantic split; deterministic data audit) | raw concentrated object and top-degree owner, independent of structure-map notation and functorial packaging |
| `SimplicialObject/Truncated/Single/Functor.lean` | `Truncated.concentrated.{mapApp,map,functor,topHom,topInv,topIso}` | ⚠️ (semantic split; deterministic data audit) | coefficient-functorial concentrated objects and symmetric top-component isomorphism |
| `SimplicialObject/Truncated/Single/Compatibility.lean` | `Truncated.concentrated.{FaceCondition,DegeneracyCondition,FaceMap,DegeneracyMap}`, `FaceMap.{precomp,postcomp}`, `DegeneracyMap.{precomp,postcomp}` | ⚠️ (semantic split; lightweight recheck pending) | reusable face/degeneracy compatibility data and both variance actions, isolated from Hom reconstruction |
| `SimplicialObject/Truncated/Single/Hom.lean` | `FaceMap.{ofHom,toHom}`, `DegeneracyMap.{ofHom,toHom}`, `concentrated.{homFromEquiv,homToEquiv}` | ⚠️ (semantic split; lightweight recheck pending) | symmetric Hom classifications, naturality, and top-component extensionality built on the object and compatibility leaves |
| `SimplicialObject/Truncated/Single/KanExtension/Skeleton.lean` | `concentrated.skeleton.{diagram,ι,map_ι,functor}` | ⚠️ (semantic split; lightweight recheck pending) | pointwise skeleton coordinates and structure-map formulas without biproduct hypotheses |
| `SimplicialObject/Truncated/Single/KanExtension/Coskeleton.lean` | `concentrated.coskeleton.{diagram,π,map_π,functor}` | ⚠️ (semantic split; lightweight recheck pending) | pointwise coskeleton coordinates and structure-map formulas without biproduct hypotheses |
| `SimplicialObject/Truncated/Single/KanExtension/{Skeleton,Coskeleton}/Biproduct.lean` | `concentrated.{skeleton,coskeleton}.biproduct.{colimitIso,limitIso,iso,natIso}` | ⚠️ (semantic split; explicit data audit) | independent natural biproduct models indexed by epic and monic simplex morphisms |
| `SimplicialObject/Truncated/Single/KanExtension/Comparison.lean`; aggregate `Single/KanExtension.lean` | `concentrated.comparison.{degree,matrix,coeff,mono}` | ⚠️ (semantic split; lightweight recheck pending) | skeleton-to-coskeleton matrix and monicity assembled only after both coordinate systems; the old path is a compatibility facade |
| `SimplicialObject/Flat.lean` | `SimplicialObject.{IsTermwiseFlat,isTermwiseFlat_iff_moduleFlat,isTermwiseFlat_of_moduleFlat}` | ✅ (Prop proof debt) | category-generic termwise flatness and its module-valued pointwise bridge are isolated from the stronger Eilenberg--Zilber theorem, so source-facing flat specializations need not be retained as duplicate core declarations |
| `SimplicialObject/Tensor/EilenbergZilber.lean` | `AlternatingFaceMapComplex.{TensorComparison.{component,component_comm},tensorComparison,tensorComparison_f}`, `ModuleCat.tensorComparison.quasiIso` | ✅ (lightweight check; Prop proof debt) | owns the concrete Alexander--Whitney chain map and its degree formula; the module comparison is stated at its canonical assumption-free level, while textbook flatness assumptions remain only in source-facing recall blocks |
| `SimplicialObject/EilenbergMacLane/Functor.lean` | `SimplicialObject.{eilenbergMacLane,eilenbergMacLane.{functor,functor_obj,functor_map}}` | ✅ (lightweight check) | explicit `Γ₀` owner, projection-safe functoriality formulas, and scoped `K(B, k)` notation |
| `SimplicialObject/EilenbergMacLane/Truncation.lean` | `eilenbergMacLane.truncation.{homApp,homApp.naturality,invApp,invApp.naturality,hom,inv,hom_comp_inv,inv_comp_hom,objIso,objIso.{hom_naturality,inv_naturality},iso,iso_app}` | ✅ (lightweight check; Prop proof debt) | component-first objectwise and functorial comparison with the concentrated truncation, with tagged simp-normalized inverse laws, symmetric coefficient naturality, and direct reduction of natural-isomorphism components to `objIso` |
| `SimplicialObject/EilenbergMacLane/Skeleton.lean` | `eilenbergMacLane.skeleton.{homApp,homApp.naturality,invApp,invApp.naturality,hom,unit_hom,inv,inv_unit,hom_comp_inv,inv_comp_hom,objIso,objIso.{hom_naturality,inv_naturality},iso,iso_app}` | ✅ (lightweight check; Prop proof debt) | symmetric component-first skeleton model: the objectwise maps, universal unit coordinates, and `objIso` require only the singular pointwise skeleton of `concentrated B k`, while uniform skeleton existence is reserved for coefficient naturality and the functorial `iso`; the coproduct model and Kan-extension availability remain separate hypotheses |
| `SimplicialObject/EilenbergMacLane/{NormalizedMoore,LowerFace}.lean` | `eilenbergMacLane.normalizedMoore.{iso,iso_app,objIso,objIso.{hom_naturality,inv_naturality},evalIso,evalIso_app,isZero_comp_eval,isZero}`, `eilenbergMacLane.normalizedMoore.lowerFace.{subobject_eq_top,subobject_eq_bot,objIso,objIso.{hom_naturality,inv_naturality},evalIso,evalIso_app,isZero_comp_eval,isZero}` | ✅ (source leaf checked; Prop proof debt) | `NormalizedMoore` owns the canonical Mathlib d₀ comparison. `LowerFace` owns the source-facing degreewise API for the canonical `Γ₀(single B k)` Eilenberg--MacLane object, built from `Truncation.degreeIso` and the signed lower-face owner; no second inverse-model `K(B, k)` surface is exported |
| `SimplexCategory/Snoc.lean` | `SimplexCategory.Hom.{snoc,snoc_apply_castSucc,snoc_apply_last,δ_last_comp_snoc,snoc_epi,extendLast,extendLast_apply_castSucc,extendLast_apply_last,extendLast_epi}` | ✅ (statement check; Prop proof debt) | independent terminal-vertex extension primitives for simplex morphisms. The data owner is below Eilenberg--MacLane extensions, so source-index and boundary calculations can reuse it without importing the extension construction |
| `SimplicialObject/EilenbergMacLane/Extension/{Index,SourceIndex,Sum,SourceSum,ShortComplex}.lean`; aggregate `Extension.lean` | `eilenbergMacLane.extension.{functor,functor_obj,functor_map,Index.{lower,upper,hom,pull,rev,rev_lower,rev_upper,revEquiv,last.{hom,pull,hom_injective,snoc_epi,snoc,hom_snoc}},Index.last.pull.rev,sum.{toCoproduct,fromCoproduct,inclusion,inclusion.{map,map_of_some,map_of_none},simplex.{functor,inclusion,inclusion.{naturality,app}},iso,iso.{hom,inv,inclusion_hom,inclusion_inv},natIso,natIso.{app,inclusion_hom,inclusion_inv}},source.{inclusion,inclusion.{rev,map,map_of_some,map_of_none},simplex.{inclusion,inclusion.{naturality,app}},iso,iso.{inclusion_hom,inclusion_inv,hom_naturality,inv_naturality},natIso,natIso.{app,hom_app,inv_app,inclusion_hom,inclusion_inv}},inclusion,projection,shortComplex,degree}` | ✅ (lightweight check; Prop proof debt) | `Index` owns the concrete two-family summand type and deterministic `Γ₀`/`d₀` partial reindexing; `SourceIndex` transports the Stacks final-face convention through the generic simplex-epi reversal owner, uses the independent `SimplexCategory.Hom.snoc` API for terminal extensions, and provides explicit pull comparison; `Sum` owns the canonical degreewise coproduct and coefficient naturality; `SourceSum` exposes the same object with source-oriented labels and structure maps, including both coproduct-leg directions, coefficient naturality, and the canonical/source inclusion bridge; `ShortComplex` owns inclusion/projection, pointwise splitting, and short exactness; the old path is a compatibility facade |
| `SimplicialObject/EilenbergMacLane/Extension/Acyclic.lean` | `eilenbergMacLane.extension.object.acyclic` | ✅ (Prop proof debt) | homological consequence isolated from the extension data and short-complex construction |
| `SimplicialObject/EilenbergMacLane/Homology.lean` | `eilenbergMacLane.homology.{functor,functor_obj,functor_map,objIso,objIso.{hom_naturality,inv_naturality},evalIso,evalIso_app,isZeroFunctor,isZero}` | ✅ (lightweight check; Prop proof debt) | functorial alternating-face homology, its natural degree-`k` identification with symmetric coefficient naturality, and functor/object-level off-degree vanishing |
| `SimplicialObject/Evaluation.lean` | `CosimplicialObject.{Pointlike,Evaluation}` | ✅ (Prop proof debt) | layered pointlike mapping-space criterion and simplicial/complex/derived evaluation |
| `SimplicialObject/Evaluation/Product.lean` | `CosimplicialObject.Pointlike.hasHomSpaces_diag` | ✅ (Prop proof debt) | product-valued diagonal reindexing preserves the pointlike Hom-space condition needed by derived comparison arguments |
| `SimplexCategory/Pointlike.lean` | `SimplexCategory.identity_hasHomSpaces` | ✅ (Prop proof debt) | identifies the identity cosimplicial simplex category as the canonical pointlike owner by reducing its mapping spaces to contractible standard simplices |
| `CosimplicialObject.lean` | Base cosimplicial-object support | ⚠️ (new augmented leaves pending lightweight check) | aggregate import for pointwise augmented evaluation, generic extra-codegeneracy contractions, degreewise pullbacks, and homotopy infrastructure |
| `CosimplicialObject/Homotopy/{Cotensor,Functoriality,Relation}.lean`; aggregate `Homotopy.lean` | `CosimplicialObject.{Homotopy,DirectedHomotopy,Homotopic}`, `Homotopy.{cast,precompPostcomp}` | ✅ (lightweight check; Prop proof debt) | `Cotensor` owns the concrete homotopy structure and evaluation against `SSet.deltaOne.endpoint`; `Functoriality` owns source/target composition; `Relation` owns the directed step and zigzag closure, while the old path is only a compatibility facade |
| `CosimplicialObject/Homotopy/DeltaOne/{Componentwise,Functoriality,Cotensor,Relation,Comparison}.lean`; aggregate `DeltaOne.lean` | `CosimplicialObject.{DeltaOneHomotopy,DeltaOneHomotopic,homotopyRel,homotopyRel_iff}`, `homotopyRel.{whiskeringRight.isMappedBy,congruence}`, `DeltaOneHomotopy.{cast,precomp,postcomp,precompPostcomp,conjugate,whiskerRight,homFamily,toHomotopy,equiv}`, `IsHomotopyEquivalence.cotensor.iff_exists_inverse` | ✅ (lightweight check; Prop proof debt) | the product-free component layer is the canonical arbitrary-category relation exposed through `homotopyRel`; the cotensor conversion remains a separate 019W branch joined only by `Comparison`, while equivalence and quotient consumers use the assumption-minimal relation |
| `CosimplicialObject/Homotopy/Equiv.lean` | `CosimplicialObject.{HomotopyEquiv,homotopyEquivalences,IsHomotopyEquivalence}`, `HomotopyEquiv.whiskerRight` | ✅ (lightweight check; Prop proof debt) | thin specialization of `HomRel.{Equiv,equivalences}` to product-free `Δ[1]` homotopy, retaining only the source-specific witness criteria and covariant transport while generic groupoid operations remain upstream |
| `CosimplicialObject/Homotopy/Equiv/Functor.lean` | `HomotopyEquiv.app.{hom,inv,hom_app,inv_app}`, `IsHomotopyEquivalence.app` | ⚠️ (static audit; lightweight recheck pending) | objectwise evaluation of functor-valued product-free homotopy equivalences, with symmetric map and component formulas |
| `CosimplicialObject/Homotopy/Opposite.lean` | `DeltaOneHomotopy.opposite.{equiv.{apply,symm_apply},ofSimplicial.hom}`, `DeltaOneHomotopic.{opposite,iff_op}`, `SimplicialObject.Homotopic.unop`, `HomotopyEquiv.opposite.{toSimplicial.{hom,inv},ofSimplicial.{hom,inv},equiv.{apply,symm_apply}}`, `SimplicialObject.Homotopy.unop.hom` | ✅ (lightweight check; Prop proof debt) | explicit opposite/unop data transport with `SimplicialObject.Homotopy.unop` retained only as a thin bridge to the canonical `DeltaOneHomotopy.opposite.ofSimplicial`; forward/inverse formulas, contravariant maps, and bundled equivalence projections remain symmetric |
| `CosimplicialObject/Homotopy/Opposite/Cotensor.lean` | `CosimplicialObject.Homotopic.iff_op` | ✅ (lightweight check; Prop proof debt) | source-facing cotensor comparison is isolated from the arbitrary-category opposite bridge; consumers that already have a `Δ[1]` cotensor can use the Stacks presentation without imposing a global finite-product instance |
| `CosimplicialObject/Homotopy/AlternatingCoface.lean` | `homotopyRel.alternatingCoface.isMappedBy`, `DeltaOneHomotopy.alternatingCoface.{components,hom,hom_eq_zero}`, `HomotopyEquiv.alternatingCoface`, `alternatingCoface.{hom,inv,isHomotopyEquivalence}`, `homotopyEquivalences.alternatingCoface`, `IsHomotopyEquivalence.alternatingCoface` | ✅ (lightweight check; concrete homotopy/equivalence data with Prop proof debt) | concrete alternating-cochain homotopy data, its relation-map instance, and a structured image retaining the chosen inverse before property-valued consequences |

### Tier 3: Algebraic resolution specializations (`Algebra/Category/`)

| Module | Owner | Status | Key declarations |
|--------|-------|--------|-----------------|
| `../Algebra/Category/CommRingCat/Under/Module.lean` | `CommRingCat.Under.{forgetToModule,forgetToModule_obj,forgetToModule_map,forgetToModule_comp_forget}` | ✅ (lightweight check; concrete functor clean, Prop proof debt) | resolution-independent forgetful functor from commutative rings under `A` to `A`-modules, with stable object, morphism, and carrier compatibility API |
| `../Algebra/Category/CommRingCat/Under/FreeAlgebra.lean` | `CommRingCat.Under.FreeAlgebra.{functor,carrier,adjunction,generator,map,comonadFunctor,polynomialFunctor,polynomialNatIso}`, `generator.iterate` | ✅ (lightweight check; generator and iteration data clean, Prop proof debt) | resolution-independent free commutative-algebra owner; its generator iteration directly specializes `Adjunction.unit.iterateApp`, while variable renaming and the comparison with the concrete polynomial model are functorial rather than merely objectwise |
| `../Algebra/Category/CommRingCat/PolynomialResolution/{Construction,Generators,Contraction/{UnderlyingSet,FreeResolution},AlternatingFace}.lean`; aggregate `PolynomialResolution.lean` | `CommRingCat.Under.PolynomialResolution.{adjunction,comonad,augmented,evaluation,face,degeneracy,freeResolution}`, `{underlying.set,freeResolution}.{extraDegeneracy,lastExtraDegeneracy,inverse,homotopyEquiv,isHomotopyEquivalence}`, `underlying.module.hom_mem`, `augmentation.{mem_quasiIso,quasiIso}` | ⚠️ (semantic split and API rename; lightweight recheck pending) | construction and generator formulas are independent of the underlying-set and free-resolution contractions and alternating-face consequences; generator iteration remains uniquely owned by `Under/FreeAlgebra`, while the module-view bridge is named by its actual source and target |
| `../Algebra/Category/ModuleCat/FreeForgetResolution/{Construction,Generators,Generators/FiniteSums,Contraction,AlternatingFace}.lean`; aggregate `FreeForgetResolution.lean` | `ModuleCat.FreeForgetResolution.{comonad,augmented,evaluation,face,degeneracy,underlying.setFunctor}`, `freeMk.{iterate,iterateNat}`, `underlying.set.{lastExtraDegeneracy,inverse,homotopyEquiv,isHomotopyEquivalence}`, `evaluation.hom_mem`, `augmentation.{mem_quasiIso,quasiIso}` | ⚠️ (semantic split and API rename; lightweight recheck pending) | the import chain separates construction, free-generator formulas, dependent finite-sum formulas, contraction, and alternating-face consequences; each downstream statement can stop at the first layer containing its mathematics |
| `../Algebra/Homology/Homotopy/Cylinder.lean` | `HomologicalComplex.cylinder.{arrowMap,arrowFunctor,map,functor,functor_obj,functor_map,left.naturality,right.naturality,projection.naturality,homEquiv,corepresentableBy}`, `cylinder.{ι₀,ι₁,π}.natTrans.app` | ⚠️ (static audit after component-API completion; lightweight recheck pending) | functorial cylinder data without projection-name shadowing, endpoint/projection natural transformations with direct objectwise component reductions, and the homotopy-triple corepresentability API |
| `../CategoryTheory/Homology/DegreewiseSplit/ShortExact.lean` | `ShortComplex.DegreewiseSplitting.{shortExactApp,shortExact}` | ✅ (lightweight check; Prop proof debt) | shape-independent passage from explicit degreewise splittings to short exact homological-complex sequences |
| `../Algebra/Homology/Homotopy/CylinderShortComplex.lean` | `ChainComplex.cylinder.{inclusion,projectionApp,projection,projection_f,shortComplex,shortComplex_f,shortComplex_g,retractionApp,sectionApp,splitting,splitting_r,splitting_s,boundary_eq}`, `ChainComplex.cylinder.shortComplex.shortExact` | ✅ (lightweight check; Prop proof debt) | component-first projection data and the canonical cylinder short complex, splitting, short exactness, and connecting-map identification; its universal property is the generic `ShortComplex.DegreewiseSplitting` API |

## Import DAG

```
Mathlib.CategoryTheory.Limits.Shapes.Products
  ├─> CategoryTheory/Functor/IndexedProduct/Basic
  │    ├─> CategoryTheory/Functor/IndexedProduct/Functoriality
  │    │    └─> CategoryTheory/Functor/IndexedProduct/HomFamily
  │    │         ├─> CategoryTheory/Functor/IndexedProduct/ConstHom
  │    │         │    └─> CategoryTheory/Functor/IndexedProduct/Coyoneda
  │    │         └─> CategoryTheory/Functor/IndexedProduct/UliftCoyoneda
  │    └─> CategoryTheory/Functor/IndexedProduct/Op
  │         └─> CategoryTheory/Functor/IndexedProduct/Op/HomFamily
  │              └─> AlgebraicTopology/CosimplicialObject/Cotensor/Base
  │                   └─> AlgebraicTopology/CosimplicialObject/Cotensor/Object
  │                        └─> AlgebraicTopology/CosimplicialObject/Cotensor/Index
  │                             └─> AlgebraicTopology/CosimplicialObject/Cotensor/Bifunctor
  │                                  └─> AlgebraicTopology/CosimplicialObject
  └─> CategoryTheory/Functor/IndexedCoproduct
       ├─> CategoryTheory/Functor/IndexedCoproduct/Tensor
       └─> CategoryTheory/Functor/IndexedCoproduct/HomFamily
            ├─> CategoryTheory/Functor/IndexedCoproduct/ConstHom
            └─> CategoryTheory/Functor/IndexedCoproduct/UliftYoneda
                 └─> AlgebraicTopology/SimplicialObject/Copower/StdSimplex

Mathlib.CategoryTheory.Limits.Shapes.Products
  + Mathlib.CategoryTheory.MorphismProperty.Limits
  └─> CategoryTheory/MorphismProperty/Limits
       └─> AlgebraicTopology/SimplicialSet/KanFibration/Limits

Mathlib.AlgebraicTopology.SimplicialSet.Basic
  └─> AlgebraicTopology/SimplicialObject/Copower
       ├─> AlgebraicTopology/SimplicialObject/Copower/Corepresentable
       ├─> AlgebraicTopology/SimplicialObject/Copower/Functor/Object
       │    ├─> AlgebraicTopology/SimplicialObject/Copower/Functor/Constant
       │    └─> AlgebraicTopology/SimplicialObject/Copower/Functor/Index
       │         ├─> AlgebraicTopology/SimplicialObject/Copower/Functor/Bifunctor
       │         │    ├─> AlgebraicTopology/SimplicialObject/Copower/Finiteness
       │         │    │    └─> AlgebraicTopology/SimplicialObject/Copower/DeltaOne/Endpoint
       │         │    │         ├─> AlgebraicTopology/SimplicialObject/Copower/DeltaOne/Homotopy
       │         │    │         └─> AlgebraicTopology/SimplicialObject/Copower/DeltaOne/Contraction
       │         │    └─> AlgebraicTopology/SimplicialObject/Copower/Projection
       │         ├─> AlgebraicTopology/SimplicialObject/Copower/Homotopy
       │         └─> AlgebraicTopology/SimplicialObject/Copower/Pushout
       ├─> AlgebraicTopology/SimplicialObject/Copower/Functor/Truncated
       ├─> AlgebraicTopology/SimplicialObject/Copower/Associativity
       └─> AlgebraicTopology/SimplicialObject/Copower/Truncation

CategoryTheory/Functor/IndexedCoproduct/ConstHom
  + AlgebraicTopology/SimplicialObject/Copower/Truncation
  └─> AlgebraicTopology/SimplicialObject/Copower/ConstHom

Mathlib.AlgebraicTopology.SimplicialSet.Basic
  + Mathlib.CategoryTheory.Functor.KanExtension.Preserves
  + Mathlib.CategoryTheory.Limits.Preserves.Ulift
  └─> AlgebraicTopology/SimplicialSet/Truncated/SkeletonULift

AlgebraicTopology/SimplicialObject/Copower/ConstHom
  + AlgebraicTopology/SimplicialSet/Truncated/SkeletonULift
  └─> AlgebraicTopology/SimplicialObject/Skeleton/Copower

AlgebraicTopology/SimplicialObject/Copower/Projection
  + AlgebraicTopology/SimplicialObject/Copower/Truncation
  └─> AlgebraicTopology/SimplicialObject/Copower/StdSimplex

Mathlib.AlgebraicTopology.SimplicialObject.Basic
  ├─> AlgebraicTopology/SimplicialObject/Augmentation
  ├─> AlgebraicTopology/SimplicialObject/Augmented/Composition/Pointwise
  ├─> AlgebraicTopology/SimplicialObject/Augmented/Composition/Whiskering
  │    └─> AlgebraicTopology/SimplicialObject/Augmented/Composition/Interchange
  └─> AlgebraicTopology/CosimplicialObject/Augmented/Composition/Pointwise
       ├─> AlgebraicTopology/CosimplicialObject/Augmented/Composition/Whiskering
       ├─> AlgebraicTopology/CosimplicialObject/Augmented/ExtraCodegeneracy
       │    + CategoryTheory/Functor/Const/Adjunction
       │    + AlgebraicTopology/CosimplicialObject/Homotopy/Equiv
       │    └─> AlgebraicTopology/CosimplicialObject/Augmented/ExtraCodegeneracy/Homotopy
       └─> AlgebraicTopology/CosimplicialObject/Augmented/LastExtraCodegeneracy
            + CategoryTheory/Functor/Const/Adjunction
            + AlgebraicTopology/CosimplicialObject/Homotopy/Equiv
            └─> AlgebraicTopology/CosimplicialObject/Augmented/LastExtraCodegeneracy/Homotopy

Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
  └─> CategoryTheory/Limits/FunctorCategory/Pointwise/Basic
       ├─> CategoryTheory/Limits/FunctorCategory/Pointwise/Product
       ├─> CategoryTheory/Limits/FunctorCategory/Pointwise/Coproduct
       ├─> CategoryTheory/Limits/FunctorCategory/Pointwise/Pullback
       └─> CategoryTheory/Limits/FunctorCategory/Pointwise/Pushout

Mathlib.CategoryTheory.Limits.Shapes.Biproducts
  └─> CategoryTheory/Limits/Shapes/Biproducts/Diagonal
       └─> AlgebraicTopology/SimplicialObject/Truncated/Single/KanExtension/{Skeleton,Coskeleton}/Biproduct

Mathlib.CategoryTheory.Limits.Shapes.Products
  ├─> CategoryTheory/Limits/Shapes/Coproducts/Diagonal
  │    └─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/Extension/Index
  │         ├─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/Extension/SourceIndex ─┐
  │         ├─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/Extension/Sum ─────────┴─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/Extension/SourceSum
  │         ├─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/Extension/ShortComplex
  │         ├─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/Extension/Acyclic
  │         └─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/Extension (compatibility facade)
  └─> CategoryTheory/Limits/Shapes/Products/Diagonal

Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
  └─> AlgebraicTopology/SimplicialSet/StdSimplexOne
       └─> AlgebraicTopology/CosimplicialObject/Homotopy/Opposite

Mathlib.Data.Fin.Tuple.Basic
  └─> AlgebraicTopology/SimplicialSet/OpenHypercovering/Matching
       └─> AlgebraicTopology/SimplicialSet/OpenHypercovering/Intersection
            └─> AlgebraicTopology/SimplicialSet/OpenHypercovering/Definition
                 ├─> AlgebraicTopology/SimplicialSet/OpenHypercovering/Properties
                 │    └─> AlgebraicTopology/SimplicialSet/OpenHypercovering/Restriction
                 ├─> AlgebraicTopology/SimplicialSet/OpenHypercovering/Refinement
                 ├─> AlgebraicTopology/SimplicialSet/OpenHypercovering/ULift
                 │    └─> AlgebraicTopology/SimplicialSet/OpenHypercovering/TopCat

Mathlib.CategoryTheory.Comma.Arrow
  └─> CategoryTheory/Arrow/Opposite

Mathlib.AlgebraicTopology.CechNerve + Mathlib.CategoryTheory.Limits.Opposites
  + CategoryTheory/Arrow/Opposite
  + CategoryTheory/Limits/WidePullback/Finite
  └─> AlgebraicTopology/Cech/Existence
       ├─> AlgebraicTopology/Cech/Nerve/Projection
       │    ├─> AlgebraicTopology/Cech/Nerve/{Augmentation,Coskeletal,LowDegree,SplitEpi/Section}
       │    │    └─> AlgebraicTopology/Cech/Nerve/SplitEpi/Homotopy
       │    └─> AlgebraicTopology/Cech/Conerve/Opposite/Basic
       └─> AlgebraicTopology/Cech/Conerve/Coprojection
            ├─> AlgebraicTopology/Cech/Conerve/{LowDegree,SplitMono/Retraction}
            │    └─> AlgebraicTopology/Cech/Conerve/SplitMono/Homotopy
            └─> AlgebraicTopology/Cech/Conerve/Opposite/{Basic,Computations,Iso}

AlgebraicTopology/SimplicialSet/DeltaOne/Endpoint
  └─> AlgebraicTopology/CosimplicialObject/Homotopy/DeltaOne/Componentwise
       └─> AlgebraicTopology/CosimplicialObject/Homotopy/DeltaOne/Functoriality
            ├─> AlgebraicTopology/CosimplicialObject/Homotopy/DeltaOne/Relation
            │    └─> AlgebraicTopology/CosimplicialObject/Homotopy/Equiv
            │         ├─> AlgebraicTopology/CosimplicialObject/Homotopy/Opposite
            │         └─> AlgebraicTopology/CosimplicialObject/Homotopy/AlternatingCoface
            └─> AlgebraicTopology/CosimplicialObject/Homotopy/DeltaOne/Cotensor
                 + AlgebraicTopology/CosimplicialObject/Homotopy/Cotensor
                 + AlgebraicTopology/CosimplicialObject/Homotopy/DeltaOne/Relation
                 └─> AlgebraicTopology/CosimplicialObject/Homotopy/DeltaOne/Comparison
                      └─> AlgebraicTopology/CosimplicialObject/Homotopy/DeltaOne (compatibility facade)

AlgebraicTopology/CosimplicialObject/Cotensor/Object
  └─> AlgebraicTopology/CosimplicialObject/Homotopy/Cotensor
       └─> AlgebraicTopology/CosimplicialObject/Homotopy/Functoriality
            └─> AlgebraicTopology/CosimplicialObject/Homotopy/Relation
                 └─> AlgebraicTopology/CosimplicialObject/Homotopy (compatibility facade)

AlgebraicTopology/SimplicialObject/Copower/Functor/Object
  └─> AlgebraicTopology/SimplicialObject/InternalHom/Representability
       ├─> AlgebraicTopology/SimplicialObject/InternalHom/Presheaf/Variance
       │    └─> AlgebraicTopology/SimplicialObject/InternalHom/RepresentableBy/Variance
       │         └─> AlgebraicTopology/SimplicialObject/InternalHom/Variance
       │              ├─> AlgebraicTopology/SimplicialObject/InternalHom/Functor/Target
       │              │    └─> AlgebraicTopology/SimplicialObject/InternalHom/Bifunctor
       │              ├─> AlgebraicTopology/SimplicialObject/InternalHom/Functor/Index
       │              ├─> AlgebraicTopology/SimplicialObject/InternalHom/Pushout/IsPullback
       │              └─> AlgebraicTopology/SimplicialObject/InternalHom/Pushout/Pullback/Map
       └─> AlgebraicTopology/SimplicialObject/InternalHom/Constant/Restriction
            └─> AlgebraicTopology/SimplicialObject/InternalHom/Constant

AlgebraicTopology/SimplicialObject/Copower/Pushout
  + AlgebraicTopology/SimplicialObject/InternalHom/Pushout/IsPullback
  └─> AlgebraicTopology/SimplicialObject/InternalHom/Pushout/ComparisonOf
       └─> AlgebraicTopology/SimplicialObject/InternalHom/Pushout/Comparison
            + AlgebraicTopology/SimplicialObject/InternalHom/Pushout/Pullback/Map
            └─> AlgebraicTopology/SimplicialObject/InternalHom/Pushout/Naturality

AlgebraicTopology/SimplicialObject/InternalHom/Pushout/IsPullback
  + AlgebraicTopology/SimplicialObject/InternalHom/Pushout/Pullback/Map
  + CategoryTheory/Limits/FunctorCategory/Pointwise/Pullback
  └─> AlgebraicTopology/SimplicialObject/InternalHom/Pushout/Pullback/Functor
       + AlgebraicTopology/SimplicialObject/InternalHom/Pushout/Naturality
       └─> AlgebraicTopology/SimplicialObject/InternalHom/Pushout/Natural
            └─> AlgebraicTopology/SimplicialObject/InternalHom/Pushout (compatibility facade)

AlgebraicTopology/SimplicialObject/Copower/StdSimplex
  + AlgebraicTopology/SimplicialObject/InternalHom/Constant/Restriction
  └─> AlgebraicTopology/SimplicialObject/InternalHom/Zero

AlgebraicTopology/SimplicialObject/Copower/Associativity
  + AlgebraicTopology/SimplicialObject/Copower/StdSimplex
  + AlgebraicTopology/SimplicialObject/InternalHom/Constant/Restriction
  └─> AlgebraicTopology/SimplicialObject/InternalHom/Degreewise

AlgebraicTopology/SimplicialObject/Copower/Finiteness
  + AlgebraicTopology/SimplicialObject/InternalHom/Constant
  + AlgebraicTopology/SimplicialObject/InternalHom/Degreewise
  + AlgebraicTopology/SimplicialSet/Dimension
  └─> AlgebraicTopology/SimplicialObject/InternalHom/Finiteness

AlgebraicTopology/SimplicialObject/Skeleton/Copower
  └─> AlgebraicTopology/SimplicialObject/Copower/Coskeleton
       + AlgebraicTopology/SimplicialObject/InternalHom/Zero
       └─> AlgebraicTopology/SimplicialObject/InternalHom/Coskeleton
            ├─> AlgebraicTopology/SimplicialObject/Skeleton/InternalHom (compatibility import)
            └─> AlgebraicTopology/SimplicialObject/InternalHom/Coskeleton/Finiteness

CategoryTheory/Limits/FiniteNonempty/Products
  ├─> CategoryTheory/Limits/Shapes/PositivePowers
  │    └─> CategoryTheory/Functor/IndexedProduct/Basic
  └─> AlgebraicTopology/SimplicialObject/Copower/Finiteness

CategoryTheory/Limits/FiniteNonempty/Products
  └─> CategoryTheory/Limits/FiniteNonempty/Criteria

Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
  └─> AlgebraicTopology/SimplicialObject/Homotopy
       └─> AlgebraicTopology/SimplicialObject/Homotopy/Relation
            ├─> AlgebraicTopology/SimplicialObject/Homotopy/AlternatingFace
            │    └─> AlgebraicTopology/SimplicialObject/Homotopy/NormalizedMoore
            │         └─> AlgebraicTopology/SimplicialObject/DoldKan/Homotopy
            └─> AlgebraicTopology/SimplicialObject/HomotopyEquiv
                 + CategoryTheory/HomRel/Equiv
                 + Algebra/Homology/Homotopy/Equiv
                 ├─> AlgebraicTopology/SimplicialObject/HomotopyEquiv/AlternatingFace
                 │    + AlgebraicTopology/SimplicialObject/Homotopy/AlternatingFace
                 └─> AlgebraicTopology/SimplicialObject/HomotopyEquiv/NormalizedMoore
                      + AlgebraicTopology/SimplicialObject/Homotopy/NormalizedMoore

Mathlib.AlgebraicTopology.DoldKan.Equivalence
  ├─> AlgebraicTopology/SimplicialObject/DoldKan/LowerFace
  │    ├─> AlgebraicTopology/SimplicialObject/DoldKan/Splitting/Decomposition
  │    │    └─> AlgebraicTopology/SimplicialObject/DoldKan/Splitting/LowerFace
  │    ├─> AlgebraicTopology/SimplicialObject/DoldKan/Reflects
  │    └─> AlgebraicTopology/SimplicialObject/Skeleton/NormalizedMoore
  ├─> AlgebraicTopology/SimplicialObject/DoldKan/Splitting/Normalized
  └─> AlgebraicTopology/SimplicialObject/Truncated/Single

ReasLib source-signed lower-face chain layer
  ├─> Algebra/Homology/HomologicalComplex/DifferentialRescale
  │    └─> AlgebraicTopology/SimplicialObject/DoldKan/LowerFace/Signed
  │         └─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/LowerFace
  ├─> AlgebraicTopology/SimplicialObject/DoldKan/Splitting/LowerFace
  │    ├─> AlgebraicTopology/SimplicialObject/DoldKan/LowerFace/Decomposition
  │    │    └─> AlgebraicTopology/SimplicialObject/DoldKan/LowerFace/Acyclic
  │    └─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/LowerFace
  └─> AlgebraicTopology/DoldKan/DegenerateComplex/Differential
       └─> AlgebraicTopology/DoldKan/DegenerateComplex/Map
            ├─> AlgebraicTopology/DoldKan/DegenerateComplex/Projection
            └─> AlgebraicTopology/SimplicialObject/DoldKan/LowerFace/Decomposition

Mathlib.AlgebraicTopology.SimplicialObject.Split
  ├─> AlgebraicTopology/SimplicialObject/Splitting
  │    └─> AlgebraicTopology/SimplicialSet/Splitting
  └─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/Index
       └─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/Construction
            ├─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/OfIso
            ├─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/Map
            ├─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/Monic
            └─> AlgebraicTopology/SimplicialObject/Truncated/Split/Category
                 ├─> AlgebraicTopology/SimplicialObject/Truncated/Split/Functors
                 └─> AlgebraicTopology/SimplicialObject/Truncated/Split/Types

AlgebraicTopology/SimplicialObject/Truncated/Splitting/{Monic,OfIso,Map}
  └─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/Monic/Transport
       + AlgebraicTopology/SimplicialObject/Truncated/Split/{Functors,Types}
       └─> AlgebraicTopology/SimplicialObject/Truncated/Splitting (compatibility facade)

AlgebraicTopology/SimplicialObject/Splitting
  + AlgebraicTopology/SimplicialObject/Truncated/Splitting/Monic
  └─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/Truncation/FromSimplicial

AlgebraicTopology/SimplicialObject/Truncated/Splitting/Monic
  └─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/Truncation/Restriction
       + AlgebraicTopology/SimplicialObject/Truncated/Split/Functors
       └─> AlgebraicTopology/SimplicialObject/Truncated/Split/Truncation/Restriction

AlgebraicTopology/SimplicialObject/Truncated/Splitting/Truncation/FromSimplicial
  + AlgebraicTopology/SimplicialObject/Truncated/Split/{Functors,Truncation/Restriction}
  └─> AlgebraicTopology/SimplicialObject/Truncated/Split/Truncation/FromSimplicial
       └─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/Truncation (compatibility facade)

Mathlib.AlgebraicTopology.SimplicialObject.Basic
  └─> AlgebraicTopology/SimplicialObject/Truncated/Single/Object
       ├─> AlgebraicTopology/SimplicialObject/Truncated/Single/Functor
       └─> AlgebraicTopology/SimplicialObject/Truncated/Single/Compatibility
            + AlgebraicTopology/SimplicialObject/Truncated/Single/Functor
            └─> AlgebraicTopology/SimplicialObject/Truncated/Single/Hom

Mathlib.AlgebraicTopology.DoldKan.Normalized
  ├─> AlgebraicTopology/DoldKan/Normalized
       └─> AlgebraicTopology/DoldKan/DegenerateSubobject
            └─> AlgebraicTopology/DoldKan/DegenerateComplex/Differential
                 └─> AlgebraicTopology/DoldKan/DegenerateComplex/Projection
                      └─> AlgebraicTopology/DoldKan/DegenerateComplex/Map
                           ├─> AlgebraicTopology/DoldKan/DegenerateComplex/Comparison
                           │    └─> AlgebraicTopology/DoldKan/DegenerateDecomposition/Comparison
                           ├─> AlgebraicTopology/DoldKan/DegenerateComplex (facade)
                           └─> AlgebraicTopology/DoldKan/DegenerateDecomposition/Degreewise
                                     └─> AlgebraicTopology/DoldKan/DegenerateDecomposition/Comparison
                                          └─> AlgebraicTopology/DoldKan/DegenerateDecomposition (facade)
AlgebraicTopology/DoldKan/DegenerateContractible
  + AlgebraicTopology/DoldKan/DegenerateDecomposition/Canonical
  + AlgebraicTopology/DoldKan/DegenerateDecomposition/Degreewise
  └─> AlgebraicTopology/DoldKan/DegenerateAcyclic
AlgebraicTopology/DoldKan/DegenerateComplex/Projection
       └─> AlgebraicTopology/DoldKan/DegenerateContractible
            └─> AlgebraicTopology/DoldKan/DegenerateAcyclic

AlgebraicTopology/DoldKan/QInftyImage + AlgebraicTopology/DoldKan/Normalized
  └─> AlgebraicTopology/DoldKan/DegenerateDecomposition/Canonical
AlgebraicTopology/DoldKan/DegenerateDecomposition/Canonical
  + AlgebraicTopology/DoldKan/DegenerateDecomposition/Degreewise
  + AlgebraicTopology/DoldKan/DegenerateComplex/Comparison
  └─> AlgebraicTopology/DoldKan/DegenerateDecomposition/Comparison

Mathlib.AlgebraicTopology.DoldKan.PInfty
  └─> AlgebraicTopology/DoldKan/QInftyImage
       ├─> AlgebraicTopology/DoldKan/QInftyImage/Evaluation
       │    ├─> AlgebraicTopology/DoldKan/DegenerateComplex/Projection
       │    └─> AlgebraicTopology/DoldKan/DegenerateComplex/Comparison
       └─> AlgebraicTopology/CosimplicialObject/DoldKan/QImage/Degenerate
            ├─> AlgebraicTopology/CosimplicialObject/DoldKan/QImage/Normalized
            ├─> AlgebraicTopology/CosimplicialObject/DoldKan/QImage/Split
            └─> AlgebraicTopology/CosimplicialObject/DoldKan/QImage/Comparison

AlgebraicTopology/CosimplicialObject/DoldKan/Normalized/Quotient
  + AlgebraicTopology/CosimplicialObject/DoldKan/QImage/{Normalized,Comparison}
  └─> AlgebraicTopology/CosimplicialObject/DoldKan/QImage/NormalizedComparison
       └─> AlgebraicTopology/CosimplicialObject/DoldKan/QImage (compatibility facade)

AlgebraicTopology/CosimplicialObject/DoldKan/Opposite
  + AlgebraicTopology/DoldKan/DegenerateComplex/Map
  └─> AlgebraicTopology/CosimplicialObject/DoldKan/Degenerate

Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
  ├─> AlgebraicTopology/DoldKan/HomotopyEquivalence
  └─> AlgebraicTopology/DoldKan/ProjectionHomotopy
       └─> AlgebraicTopology/DoldKan/DegenerateContractible

Mathlib.AlgebraicTopology.SimplexCategory.Basic
  ├─> AlgebraicTopology/SimplexCategory/EpiMono
  │    ├─> AlgebraicTopology/SimplexCategory/EpiMono/Biproduct
  │    │    └─> AlgebraicTopology/SimplicialObject/Truncated/Single/KanExtension/{Skeleton,Coskeleton}/Biproduct
  │    └─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/Extension/Index
  │         └─> AlgebraicTopology/SimplicialObject/EilenbergMacLane/Extension/SourceIndex
  ├─> AlgebraicTopology/SimplexCategory/Truncated/EpiMono
  │    └─> AlgebraicTopology/SimplicialObject/Truncated/Splitting/Index
  └─> AlgebraicTopology/SimplexCategory/Truncated/Finite
       ├─> AlgebraicTopology/SimplexCategory/Truncated/KanExtension/FiniteInstances
       └─> AlgebraicTopology/SimplexCategory/Truncated/KanExtension/FiniteConnected

CategoryTheory/Functor/{LeftKanExtension,RightKanExtension}/Map
  └─> AlgebraicTopology/SimplicialObject/Truncated/KanExtension/Pointwise
       ├─> AlgebraicTopology/SimplicialObject/Truncated/KanExtension/Between
       │    └─> AlgebraicTopology/SimplexCategory/Truncated/KanExtension/Between/Transfer
       │         └─> AlgebraicTopology/SimplicialObject/Truncated/KanExtension/Between/Restriction
       ├─> AlgebraicTopology/SimplicialObject/Truncated/{Skeleton,Coskeleton}/Degreewise
       ├─> AlgebraicTopology/SimplicialObject/Truncated/{Skeleton/Colimits,Coskeleton/Limits}
       └─> AlgebraicTopology/SimplicialObject/Truncated/Adjunction

AlgebraicTopology/SimplicialObject/Truncated/Single/Functor
  + AlgebraicTopology/SimplicialObject/Truncated/KanExtension/Pointwise
  + AlgebraicTopology/SimplexCategory/EpiMono
  ├─> AlgebraicTopology/SimplicialObject/Truncated/Single/KanExtension/Skeleton
  │    └─> AlgebraicTopology/SimplicialObject/Truncated/Single/KanExtension/Skeleton/Biproduct
  └─> AlgebraicTopology/SimplicialObject/Truncated/Single/KanExtension/Coskeleton
       └─> AlgebraicTopology/SimplicialObject/Truncated/Single/KanExtension/Coskeleton/Biproduct

AlgebraicTopology/SimplicialObject/Truncated/Single/KanExtension/{Skeleton,Coskeleton}/Biproduct
  + AlgebraicTopology/SimplicialObject/Truncated/Adjunction
  └─> AlgebraicTopology/SimplicialObject/Truncated/Single/KanExtension/Comparison
       └─> AlgebraicTopology/SimplicialObject/Truncated/Single/KanExtension (compatibility facade)

AlgebraicTopology/SimplicialObject/Truncated/Matching/{Degeneracy,Limit}
  └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/Representability
       └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/Extension/UniversalProperty
            ├─> AlgebraicTopology/SimplicialObject/Truncated/Matching/Extension/Construction
            └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/Extension/PartialRightAdjoint

AlgebraicTopology/SimplicialObject/Truncated/Matching/Extension/{Construction,PartialRightAdjoint}
  └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/Extension (compatibility facade)

AlgebraicTopology/SimplicialObject/Truncated/Matching/FaceFamily
  ├─> AlgebraicTopology/SimplicialObject/Truncated/Matching/Degeneracy
  └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/FaceFamily/Presheaf
       ├─> AlgebraicTopology/SimplicialObject/Truncated/Matching/FaceFamily/Cone
       │    └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/Limit
       └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/SimplicialSet/Representability

AlgebraicTopology/SimplicialObject/Truncated/StructureMaps
  + Mathlib.AlgebraicTopology.SimplicialSet.Basic
  └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/SimplicialSet/Tuple
       + AlgebraicTopology/SimplicialObject/Truncated/Matching/FaceFamily/Presheaf
       └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/SimplicialSet/Representability
            + AlgebraicTopology/SimplicialObject/Truncated/Matching/Representability
            └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/SimplicialSet/Comparison
                 + AlgebraicTopology/SimplicialObject/Truncated/Coskeleton/Successor
                 └─> AlgebraicTopology/SimplicialObject/Truncated/Coskeleton/Successor/SimplicialSet
                      └─> AlgebraicTopology/SimplicialObject/Truncated/Matching/SimplicialSet (compatibility facade)

CategoryTheory/Functor/RightKanExtension/Limits
  + AlgebraicTopology/SimplicialObject/Truncated/KanExtension/Pointwise
  └─> AlgebraicTopology/SimplicialObject/Truncated/Coskeleton/Limits

CategoryTheory/Functor/LeftKanExtension/Colimits
  + AlgebraicTopology/SimplicialObject/Truncated/KanExtension/Pointwise
  └─> AlgebraicTopology/SimplicialObject/Truncated/Skeleton/Colimits

CategoryTheory/Limits/FiniteConnected/Preserves
  + Mathlib.CategoryTheory.Functor.KanExtension.Preserves
  + AlgebraicTopology/SimplicialObject/Truncated/Coskeleton/Existence
  └─> AlgebraicTopology/SimplicialObject/Truncated/Coskeleton/Preserves
       └─> AlgebraicTopology/SimplicialObject/Truncated/Coskeleton/Over

CategoryTheory/Endofunctor/Iteration/Natural
  └─> CategoryTheory/Endofunctor/Iteration/Positive
       ├─> CategoryTheory/Endofunctor/Iteration/Center
       │    └─> CategoryTheory/Endofunctor/ResolutionWhiskering/Center
       ├─> CategoryTheory/Endofunctor/Iteration/Simplicial
       │    └─> CategoryTheory/Endofunctor/ComonadResolution/{Realization,Generators,Construction,Augmentation,Evaluation}
       │         ├─> CategoryTheory/Endofunctor/ResolutionWhiskering/{Interchange,Center}
       │         ├─> Algebra/Category/CommRingCat/PolynomialResolution
       │         └─> Algebra/Category/ModuleCat/FreeForgetResolution
       └─> CategoryTheory/Endofunctor/Iteration/Cosimplicial
            └─> CategoryTheory/Endofunctor/MonadResolution/{Realization,Generators,Construction,Augmentation,Evaluation}

AlgebraicTopology/SimplicialObject/DoldKan/UnderlyingHomotopyEquivalence
  └─> AlgebraicTopology/SimplicialObject/DoldKan/UnderlyingHomotopyEquivalence/Functor
       ├─> AlgebraicTopology/SimplicialObject/DoldKan/UnderlyingHomotopyEquivalence/ModuleCat
       └─> AlgebraicTopology/SimplicialObject/Augmented/AlternatingFace
            └─> AlgebraicTopology/SimplicialObject/Augmented/AlternatingFace/ModuleCat
                 ├─> Algebra/Category/CommRingCat/PolynomialResolution
                 └─> Algebra/Category/ModuleCat/FreeForgetResolution

AlgebraicTopology/DoldKan/Equivalence
  └─> AlgebraicTopology/DoldKan/Exact

Algebra/Homology/Homotopy/Cylinder
  └─> Algebra/Homology/Homotopy/CylinderShortComplex

CategoryTheory/Homology/DegreewiseSplit
  └─> CategoryTheory/Homology/DegreewiseSplit/ShortExact
        └─> Algebra/Homology/Homotopy/CylinderShortComplex

CategoryTheory/MorphismProperty/LiftingProperty/ChosenLift
  └─> CategoryTheory/MorphismProperty/LiftingProperty/Splitting
       + AlgebraicTopology/SimplicialSet/DeltaOne/Endpoint
       + AlgebraicTopology/SimplicialSet/TrivialKanFibration
       └─> AlgebraicTopology/SimplicialSet/TrivialKanFibration/HomotopyEquiv

AlgebraicTopology/CosimplicialObject/Homotopy/AlternatingCoface
  + AlgebraicTopology/CosimplicialObject/DoldKan/QImage/NormalizedComparison
  └─> AlgebraicTopology/CosimplicialObject/DoldKan/Homotopy
       └─> AlgebraicTopology/CosimplicialObject/DoldKan/HomotopyEquiv
            └─> AlgebraicTopology/CosimplicialObject/Homotopy/Equiv/QuasiIso

AlgebraicTopology/CosimplicialObject/DoldKan/Decomposition/Normalized
  + AlgebraicTopology/CosimplicialObject/DoldKan/QImage/NormalizedComparison
  + AlgebraicTopology/CosimplicialObject/DoldKan/QImage/Split
  └─> AlgebraicTopology/CosimplicialObject/DoldKan/Decomposition/Canonical
       └─> AlgebraicTopology/CosimplicialObject/DoldKan/Decomposition/Comparison
            └─> facade `CosimplicialObject/DoldKan/Decomposition.lean`

AlgebraicTopology/CosimplicialObject/DoldKan/Normalized/Quotient
  + AlgebraicTopology/CosimplicialObject/DoldKan/Normalized/Moore
  └─> AlgebraicTopology/CosimplicialObject/DoldKan/Normalized/MooreComparison
       └─> AlgebraicTopology/CosimplicialObject/DoldKan/Normalized/Equivalence
            └─> facade `CosimplicialObject/DoldKan/Normalized.lean`

AlgebraicTopology/CosimplicialObject/DoldKan/Normalized/MooreComparison
  + AlgebraicTopology/CosimplicialObject/DoldKan/QImage/NormalizedComparison
  └─> AlgebraicTopology/CosimplicialObject/DoldKan/Normalized/Comparison (compatibility facade)
       └─> AlgebraicTopology/CosimplicialObject/DoldKan/Homotopy
```

## Naming Conventions

| Original (Chap14) | Shared lib | Rationale |
|--------------------|-----------|-----------|
| `homFromCosimplicialSet` | `Functor.indexedProd` | General, not cosimplicial-specific |
| `homFromSimplicialSet` | `CosimplicialObject.cotensor` | Mathematical term |
| `simplicialCopower` | `SimplicialObject.copower` | In namespace |
| `SimplicialCopowerHomFamily` | `Functor.indexedCoprod.HomFamily` | Indexing-category-generic compatible family |
| `simplicialCopowerCompatibleFamilyFunctor` | `Functor.indexedCoprod.HomFamily.functor` | Generic target-variable functor |
| `simplicialCopowerCompatibleFamilyCorepresentableBy` | `Functor.indexedCoprod.HomFamily.corepresentableBy` | Generic universal property |
| `simplicialCopowerFunctor` | `SimplicialObject.copower.functor` | In namespace |
| `simplicialCopowerIndexHom` | `SimplicialObject.copower.indexHom` | In namespace |
| `prePostcomposeAugmented` | `SimplicialObject.Augmented.whisker` | the two mathematical whiskering variables are explicit; one-sided uses are `precompose` and `postcompose` |
| `maxIndexHomotopy` / `minIndexHomotopy` | `SimplicialObject.copower.{max,min}.homotopy` | endpoint-indexed copower homotopies are grouped under the corresponding index map |
| `augmentHomEquivZeroSimplex` | `SimplicialObject.Augmentation.equiv` | layered generic augmentation/zero-simplex classifier |
| `augmentationZeroSimplex` / `augmentHomFromZeroSimplex` | `SimplicialObject.Augmentation.zeroSimplex` / `.ofZeroSimplex` | extraction and reconstruction are separated into short owner-local names |
| `hasCoproduct_of_finite_nonempty` | `Limits.hasCoproduct_of_finite_of_nonempty` | Matches the finite-product dual |
| `simplicialCopower_hasCoproducts_of_finite_nonempty_zero` | `SimplicialObject.HasCopowers.ofFiniteNonempty` | Exact copower hypothesis route |
| `simplicialHomPresheaf` | `SimplicialObject.internalHom.presheaf` | In namespace |
| `simplicialHom` | `SimplicialObject.internalHom` | In namespace |
| `simplicial_hom_precomp` | `SimplicialObject.internalHom.precomp` | camelCase, in namespace |
| `deltaOneHomotopic_iff_opposite_simplicial_homotopy_zigzag` | `CosimplicialObject.DeltaOneHomotopic.iff_op` | canonical relation-level opposite bridge |
| `single_degree_truncated` | `Truncated.concentrated` | camelCase, avoids `single` clash |
| `eilenberg_maclane_object` | `SimplicialObject.eilenbergMacLane` | camelCase, in namespace |
| `eilenbergMacLane.normalizedMoore.iso` | `eilenbergMacLane.normalizedMoore.iso` | Short, in namespace |
| `cechConerve.retraction.hom` | `SplitMono.cechConerve.retraction.hom` | packages the chosen splitting through mathlib's canonical `SplitMono` owner |
| `cosimplicialHomSSet` | `CosimplicialObject.Pointlike.homSSet` | mapping simplicial set is owned by the pointlike condition it supports |
| `CosimplicialObjectHasPointlikeHomSpaces` | `CosimplicialObject.Pointlike.HasHomSpaces` | condition owner is separated from the long historical predicate name |
| `cosimplicialObjectHasPointlikeHomSpaces_iff_terminal_from_isHomotopyEquivalence` | `CosimplicialObject.Pointlike.hasHomSpaces_iff` | criterion is grouped under the pointlike condition |
| `cosimplicialEvaluationSimplicialObject` / `cosimplicialEvaluationComplex` / `cosimplicialEvaluationToDerived` | `CosimplicialObject.Evaluation.{simplicial,complex,toDerived}` | evaluation stages are grouped by mathematical role |
| `HasPointwiseRightKanExtensions` | `SimplicialObject.Truncated.HasPointwiseCoskeletons` | the domain-facing alias exposes the general pointwise right-Kan-extension predicate at the coskeleton boundary |
| `HasRightKanExtensionsBetween` | `SimplicialObject.Truncated.Between.HasCoskeletons` | the truncation-level relation is explicit in the `Between` namespace and delegates to the general right-Kan-extension predicate |
| `stdSimplexHomEquiv` | `SSet.Truncated.stdSimplex.homEquiv` | truncated standard-simplex representability is grouped under its object owner |
| `finTwoEquivToFun` / `finTwoEquivInvFun` | `SSet.OpenHypercovering.MatchingIndices.finTwoEquiv.{toFun,invFun}` | matching-index maps are projections of one equivalence, not independent global declarations |
| `restrictToNonempty_*` | `SSet.OpenHypercovering.restrictToNonempty.*` | restriction data, computations, and transfer lemmas share one owner |
| `simplicialSpaceMap*` / `augmentedSimplicialSpace` | `SSet.OpenFamily.simplicialSpace.{map,augmented}` | topological realization helpers are grouped under the simplicial-space construction |
| `evaluationBinaryProductIso` / `evaluationPullbackIso` | `Limits.FunctorCategory.evaluation.{productIso,pullbackIso}` | all evaluation comparisons share one owner and expose symmetric `.fst` / `.snd` formulas |
| `simplicialResolutionAugmentation` / `realizationAugmentation` | `Comonad.simplicialResolution.augmentation` / `EndofunctorResolution.Realization.augmentation` | canonical data stays on the comonad resolution, while supplied realizations use their witness directly |
| per-object comonad-resolution wrappers | `Comonad.simplicialResolution.eval` / `.evalFunctor` | evaluation is functorial in the resolved object and in the comonad |
| `polynomialResolution` / `freeForgetResolution` | `CommRingCat.Under.PolynomialResolution` / `ModuleCat.FreeForgetResolution` | algebraic instances specialize the shared comonad resolution and adjunction contraction; their bracket/freeMk lemmas are computation bridges, not duplicate homotopy owners |

## Downstream Usage

Import shared lib modules directly instead of Chap14 files:
```lean
import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy
import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy.AlternatingFace
import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy.NormalizedMoore
import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv.AlternatingFace
import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv.NormalizedMoore
import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.UnderlyingHomotopyEquivalence.Functor
import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.UnderlyingHomotopyEquivalence.ModuleCat
import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.AlternatingFace
import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.AlternatingFace.ModuleCat
import ReasLib.AlgebraicTopology.DoldKan.Equivalence
import ReasLib.AlgebraicTopology.DoldKan.Exact
import ReasLib.AlgebraicTopology.DoldKan.AlternatingFaceMapComplex
import ReasLib.AlgebraicTopology.CosimplicialObject.Cotensor
import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy
import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne
import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv
import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Opposite
import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.AlternatingCoface
import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage
import ReasLib.AlgebraicTopology.SimplicialSet.StdSimplex
import ReasLib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering
import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Corepresentable
import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Projection
import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Finiteness
import ReasLib.AlgebraicTopology.SimplicialObject.Augmentation
import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation
import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom
import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Finiteness
import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Coskeleton.Finiteness
import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Between.Restriction
import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Limits
import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching
import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.FaceFamily
import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.FaceFamily.Cone
import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.SimplicialSet
import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.KanExtension
import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Skeleton
import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.NormalizedMoore
import ReasLib.AlgebraicTopology.Cech.Existence
import ReasLib.AlgebraicTopology.Cech.Conerve.SplitMono.Retraction
import ReasLib.AlgebraicTopology.Cech.Conerve.SplitMono.Homotopy
import ReasLib.Algebra.Category.CommRingCat.Under.Module
import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution
import ReasLib.Algebra.Category.ModuleCat.FreeForgetResolution
```

## Proof Debt

Deferred `sorry` obligations occur only in propositions or proof-valued structure fields (functor
laws, naturality, transport, and coherence). No `sorry` supplies a non-`Prop` carrier, map,
operation, recursive stage, or other concrete computational datum; canonical data owners may still
inherit `sorryAx` from their deferred law fields.
