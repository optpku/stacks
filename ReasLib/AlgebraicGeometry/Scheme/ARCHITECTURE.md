# Scheme Support

This directory contains reusable scheme-level infrastructure.  Chapter files
should import the narrowest leaf that supplies their mathematical data, and use
the local convenience import only when they need the complete API family.

## Affine Limits

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `AffineScheme/Limits` | Limits of affine schemes and the explicit tensor-product model for binary products of spectra. | `AffineScheme.forgetToLocallyRingedSpace_preservesLimits`, `SpecProduct.limitCone`, `prodSpecIso`, and its two projection formulas. |

`SpecProduct.limitCone` is obtained by applying the right-adjoint `Scheme.Spec` to Mathlib's
explicit coproduct cocone on `R ⊗[ℤ] S`; consequently `prodSpecIso` and its inverse are
independent of the project-level deferred preservation instance.

## Relative Projective Spectra

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `RelativeProj/Degree/Basic` | Degreewise relative projective-spectrum functors and their explicit fiber-product functors. | `RelativeProjDegreeFunctor`, `relativeProjDegreeBaseChangeFunctor`, raw point maps, and `TypeCat` map laws. |
| `RelativeProj/Degree/GradedPullback` | Concrete pullback data for graded algebra sheaves. | `RelativeProjGradedPullback`, `degreeMap`, and `spec`. |
| `RelativeProj/Degree/Comparison` | Pointwise comparison data between a pulled-back functor and a base-changed functor. | `RelativeProjDegreeFunctorPullback` and `RelativeProjDegreeFunctorBaseChangeComparison`. |
| `RelativeProj/Degree/BaseChange` | The natural base-change isomorphism and its component computations. | `relativeProjDegreeFunctorBaseChangeIso`, `relativeProjDegreeFunctorBaseChangeIso_homApp`, and `relativeProjDegreeFunctorBaseChangeIso_invApp`. |
| `RelativeProj/Degree` | Convenience import for all degreewise relative-projective-spectrum leaves. | Import for several layers of the degreewise API. |
| `RelativeProj` | Convenience import for all reusable relative-projective-spectrum infrastructure. | Default import for applications of relative `Proj`. |

Dependency direction:

```text
Basic -> GradedPullback -> Comparison -> BaseChange
Basic, GradedPullback, Comparison, BaseChange -> Degree -> RelativeProj
```

The owners live in the `AlgebraicGeometry.Scheme` namespace.  Applications that
only construct or reindex points should import `RelativeProj/Degree/Basic`.
Applications that formulate an actual graded-algebra base-change comparison
should import `RelativeProj/Degree/BaseChange`, or simply `RelativeProj` when
they also use several supporting layers.  `ReasLib.AlgebraicGeometry` reexports
`RelativeProj` for broad algebraic-geometry developments.

## Indexed Spectra

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Spec/FractionRing` | The two affine spectrum maps associated to a pair of subrings with a common fraction field. | `FractionRing.SubringPair.specLeft` and `specRight`. |
| `Spec/FractionRing/Family` | Component spectra and covering theorems for a finite family of fraction subrings. | `FractionRing.SubringFamily.{specComponent, specComponents_cover_of_pairwiseTensorSurjective}` and the closed-point uniqueness theorem. |
| `Coproduct` and `Coproduct/Subfamily` | Canonical summand and subfamily inclusions for arbitrary coproducts of schemes. Support is defined from raw point ranges, independently of the open-immersion proof, with bundled-open membership and source-change bridges. | `Scheme.Coproduct.{subfamily, inclusion, support, mem_support_iff, mem_support_iff_opensRange, support_comp_of_surjective, support_iso_hom}` and the open-immersion instances. |
| `ProductSpectrum` | Restriction from an indexed product of rings to a subproduct and its spectrum map. | `Scheme.ProductSpectrum.{family, subfamily, restriction, inclusion, support, support_comp_of_surjective, support_iso_hom}`. |
| `ProductSpectrum/SigmaSpec` | Same-universe comparison between finite product spectra and coproducts, including subfamilies and transport of their subobject lattices. | `Scheme.ProductSpectrum.{toCoproduct, toCoproduct_sigmaSpec, coproduct_support_toCoproduct, subobjectOrderIso}` and `sigmaSpecIso.{subfamily,inclusion}`; the standalone subfamily comparison requires only `[Finite J]`, while ambient transport requires `[Finite ι]`. |
| `ProductSpectrum/SigmaSpec/FieldSpectra` | Field-specific support/order exchange across the finite same-universe `sigmaSpec` comparison. | `Scheme.ProductSpectrum.FieldSpectra.{subobjectEquivSet_sigmaSpec, subobjectSupport_sigmaSpec}`; the generic comparison remains independent of field hypotheses. |
| `Coproduct/FieldSpectra` | Choice-free classification of subobjects of an arbitrary coproduct of field spectra by subsets of the summand type. | `Scheme.Coproduct.FieldSpectra.{subsetSubobject, subobjectSupport, subobject_eq_support, subobjectEquivSet}`; representative-level `support_isoOver_of_mono` and `exists_subset_isoOver_of_mono` remain source bridges, while `exists_subset_iso_of_mono` is the target-free ordinary-scheme companion. |
| `ProductSpectrum/FieldSpectra` | Choice-free, universe-polymorphic classification of subobjects of a finite product spectrum of fields. | `Scheme.ProductSpectrum.FieldSpectra.{subsetSubobject, subobjectSupport, subobject_eq_support, subobjectEquivSet}`; only the classification step requires `[Finite ι]`, while support and inclusion computations do not. `exists_subset_iso_of_mono` forgets the ambient target for ordinary scheme consumers. |

The product-spectrum core accepts a family in `CommRingCat`, matching the ambient categorical
API and avoiding raw-carrier wrappers. Field leaves provide human-facing specializations, while
the generic coproduct owner works for arbitrary schemes.  The field leaves classify categorical
subobjects directly by an order isomorphism with `Set ι`; their older `Nonempty`/`Exists`
statements remain source-facing representative bridges.  No concrete isomorphism is selected
from a deferred existence proof.

## Fibre Products And Graphs

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Pullback/Opens` | Compatible restrictions of both factors and the base open inside a scheme fibre product. | `Scheme.Pullback.mapResLE` is the explicit `pullback.map` owner; `mapResLE_fst` and `mapResLE_snd` are its simp/reassociation projection glue, while `mapResLE_isOpenImmersion` and `opensRange_mapResLE` expose the geometric image. |
| `Pullback/OpenCover` | The canonical affine open cover of a fibre product induced by affine covers of the base and both local inverse images. | `Scheme.Pullback.openCover` retains the explicit fibre-product charts and `openCover_isAffine` proves their local affineness; `affineOpenCover` packages the same opens as a directly consumable `Scheme.AffineOpenCover`, with `affineOpenCover_opensRange` connecting both layers. Coverage and affine-open range facts are inherited from Mathlib's `Scheme.OpenCover.isOpenCover_opensRange` and `isAffineOpen_opensRange`. |
| `Pullback/ResidueField` | The categorical residue-field map attached to the tensor-product prime of a fibre-product point. | `Scheme.Pullback.SpecOfPoint.{eq_map_closedPoint, residueFieldMap, algebraMap_residueFieldMap, residueFieldMap_isIso, residueFieldMap_spec}` exposes both the ring-level factorization and its `Spec` square. Deferred invertibility remains an ordinary theorem, and no explicit iso or typeclass-selected inverse is packaged until a proof-complete canonical inverse owner is available. |
| `Pullback/Forget` | The concrete canonical scheme pullback cone after passage to locally ringed spaces. | `Scheme.forgetToLocallyRingedSpace_preservesPullbacks`, `Scheme.forgetToLocallyRingedSpace_hasPullback`, and `Scheme.Pullback.isPullback_toLocallyRingedSpace` expose both reusable preservation/availability instances and the named `IsPullback` bridge for `pullback.fst`/`pullback.snd`. |
| `Pullback/Topology` | Underlying-space pullback squares along preimmersions, with the residue-field and stalk-fiber source facades. | `IsPreimmersion.{isPullback_toTop_of_right, isPullback_toTop_of_left}` is the arbitrary-square owner; `Scheme.Pullback.{fiber_isPullback_toTop, fromSpecStalk_isPullback_toTop}` are thin named specializations for downstream chapter-style use. |
| `Pullback/Subset` | The set-theoretic fibre product of two subsets along arbitrary scheme morphisms. | `Scheme.Pullback.subset`, its membership/intersection forms, projection `MapsTo` facts, monotonicity, and pullback-map naturality. `map_mapsTo_subset_of_mapsTo` is the target-subset form; `map_mapsTo_subset` remains the image-specialized convenience form. |
| `Morphism/Graph` | Scheme-specific geometric instances for the generic categorical `pullback.graph`. | `Scheme.Hom.{graph_isImmersion, graph_isClosedImmersion, graph_quasiCompact}` are both named statement terms and automatic inference endpoints. |
| `Morphism/Sections` | Geometric properties of a section from its retraction equation. | `Scheme.Hom.Section.{isImmersion, isClosedImmersion, quasiCompact}`; the ambient separatedness or quasi-separatedness hypothesis is supplied by the corresponding morphism instance. |
| `Morphism/Preimmersion` | The explicit-certificate view of Mathlib's canonical preimmersion-to-monomorphism instance. | `IsPreimmersion.mono` accepts an ordinary `IsPreimmersion f` term, allowing source and bridge declarations to reuse Mathlib's owner without installing a local instance or adding a localization-specific wrapper. |
| `Spec/Mono` | The reusable affine-spectrum variance bridge from an epimorphism of commutative rings to a monomorphism of schemes. | `AlgebraicGeometry.Spec.map_mono_of_epi` is an explicit theorem; it avoids a broad global `Mono (Spec.map f)` instance while retaining the categorical fact for downstream use. Localization-specific source examples should use the canonical `IsPreimmersion.of_isLocalization` bridge. |
| `Morphism/QuasiCompact` | Affine-cover detection of quasi-compact morphisms and the specialization-closed image criterion. | `Scheme.Hom.{quasiCompact_iff_pullback_compactSpace, quasiCompact_iff_exists_affineOpenCover, isClosed_range_of_stableUnderSpecialization, isClosed_range_iff_stableUnderSpecialization}`. The affine-cover index universe is independent of the scheme universe, and the implication helper is exposed independently for consumers that already have stability under specialization. |
| `Morphism/Immersion` | Relative quasi-compactness of equalizer inclusions in a scheme slice, together with the Scheme-to-locally-ringed-space closed-immersion bridge. | `Scheme.Hom.{isClosedImmersion_toLRSHom, isClosedImmersion_of_toLRSHom}`, `closedSubscheme_ι_toLRSHom_isClosedImmersion`, and the Mathlib canonical immersion instance; `equalizer_quasiCompact` adds the instance forced by a quasi-separated target morphism. |
| `Morphism/ClosedImmersion` | Range recognition for factorization through an arbitrary closed immersion from a reduced source, and class-driven closed-immersion construction. | `IsClosedImmersion.{ker_le_ker_iff_range_subset, exists_lift_iff_range_subset, existsUnique_lift_iff_range_subset, of_isClosedEmbedding_of_surjectiveOnStalks}`; Mathlib owns the concrete `lift` and `lift_fac`. |
| `Morphism/Separated` | The lightweight bridge from relative to absolute separatedness. | `Scheme.Hom.source_isSeparated`. |
| `Morphism/Separated/AffineOpen` | Affine-intersection consequences for a separated morphism over a separated target, with explicit-witness companions. | `Scheme.Hom.{isAffineOpen_inf, interToProduct_isClosedImmersion}` and the tagged lower-level `IsAffineOpen.inf_of_isSeparated`, `Scheme.Opens.isClosedImmersion_interToProduct_of_isSeparated` bridges. |
| `Morphism/AffineOpenPair` | Explicit data and the definitionally stable existential property for two affine opens lying over one affine target open. | `Scheme.Hom.{CommonAffineTarget, HasCommonAffineTarget, hasCommonAffineTarget_iff_nonempty, hasCommonAffineTarget_comm}` and `CommonAffineTarget.swap`. |
| `Morphism/AffineOpenPair/Sections` | Scheme-level packaging of the generic relative section-pushout comparison by common-target data. | `CommonAffineTarget.sectionsComparison` and `CommonAffineTarget.sectionsComparison_surjective_iff`. |
| `Morphism/Separated/AffineCriterion` | Relative section-pushout and absolute tensor criteria for separatedness. | `CommonAffineTarget.sectionsComparison_surjective`, the symmetric `isSeparated_iff_exists_affineNeighborhoods*` owners, and the fine-grained `isSeparated_of_exists_affineNeighborhoods*` constructors. |
| `Morphism/QuasiSeparated` | Compact-intersection criteria for quasi-separated morphisms, with finite affine covers kept as a presentation bridge. | `pullbackMapDesc_quasiCompact`, `AffineOpenCover.{HasCompactIntersections, quasiSeparatedSpace_iff_hasCompactIntersections, hasCompactIntersections_iff_finiteCover}`, and the `Hom.quasiSeparated_iff_*` fixed-cover and source-facing bridges. Cover indices are universe-polymorphic, including independent outer and inner covers in the nested criterion. |
| `Morphism/Separated/Product` | Separatedness and quasi-separatedness of binary product maps in a scheme slice. | Stable semantic instances `isSeparated_overProdMap` and `quasiSeparated_overProdMap`. |
| `Opens/IntersectionProduct` | The canonical map from an intersection of opens to their product. | `Scheme.Opens.interToProduct` and its closed-immersion instance. |

The pullback-cover owner is intentionally separate from a particular descent or
approximation argument: it only records the cover construction and its local
affineness. The residue-field leaf complements mathlib's point-classification
equivalence with the two canonical comparison maps used after choosing the
associated tensor-product prime. The graph datum lives in
`ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph` and takes an explicit commuting triangle;
`pullback.graphBaseChangeMap` and `pullback.graph_isPullback` identify it as the base change of the
target diagonal. The scheme leaf only adds geometric instances. The separated affine criterion is layered over
`PresheafedSpace.Hom.sectionPushoutToIntersection`, so its algebraic core does not depend on
schemes. `Scheme.Hom.CommonAffineTarget` packages only the directional scheme data needed to feed
that generic comparison; its `HasCommonAffineTarget` companion remains the proof-facing existence
property.

## Valuative Realizations

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Topology/Valuation` | General valuation-ring realizations of specializations, indexed by the explicit residue-field map and retaining the valuation subring and scheme morphism as data. | `Specializes.ValuationRealization`, its tagged structure projections, `residueFieldMap`, the map-index `cast` bridge, `genericMap`, `genericMap_eq`, `toValuativeCommSq` for postcomposition with an arbitrary scheme morphism, `genericMap_closedPoint`, `map_genericPoint`, bundled `spec`, `specializes`, `nonempty`, and `nonempty_iff_specializes` API; the general `Specializes.map_genericPoint_of_fractionSq` bridge for an arbitrary fraction field; and `exists_valuationRing_morphism_basic`/`exists_valuationRing_morphism` as the basic and prescribed-field source-facing producers. |
| `Topology/DiscreteValuation` | DVR realizations under locally Noetherian hypotheses, including a concrete prescribed-field model. | `Specializes.DvrRealization` with its `genericMap`, `genericMap_closedPoint`, the shared `FieldValuedPoint` bundle `fieldPoint` and its source/map/image readouts, proof-indexed `residueFieldMapOf` and its proof-independence bridge, `genericMap_eq_of`, `genericSq_of`, and their canonical `genericMap_eq`/`genericSq` readouts, `toValuativeCommSq`, together with `spec`, `specializes`, `nonempty`, and `nonempty_iff_specializes`; and the map-oriented `DvrRealization.WithFieldMap`, which extends `ValuationRealization` and exposes its map-index `cast`, `residueFieldMap`, `genericMap`, `genericMap_toDvr`, `nonempty`, and `toDvrRealization`. `WithFractionField` is the source-facing Algebra specialization. The promoted explicit-map producer is `DvrRealization.exists_commSq_of_map`; `exists_discreteValuationRing_morphism`, the Algebra-shaped `exists_discreteValuationRing_morphism_commSq` bridge, and `_with_prescribed_fractionField` retain the 054F source surfaces. Chap28 checks these owners directly and adds no chapter-local aliases. |
| `Morphism/ValuativeCriterion/DVR/Realization` | One-way bridges from explicit specialization realizations to the DVR-valuative-square owners. | `DvrRealization.toDvrValuativeCommSq` and `DvrRealization.WithFieldMap.toDvrValuativeCommSqAt`; this leaf depends on both topology realization data and the morphism criterion, while neither topology leaf imports it. |

The general realization stores the chosen residue-field morphism explicitly, matching
`Scheme.SpecToEquivOfField`; `RingHom.toAlgebra` remains the canonical adapter when an algebra API
is genuinely needed, rather than being wrapped or registered as a realization-dependent instance.
Algebra structures are a source-facing specialization used by `WithFractionField`, while
`WithFieldMap.nonempty` states finite type directly for the explicit ring homomorphism.
`DvrRealization` stores the noncanonical DVR and scheme morphism explicitly, while
the bundled existence API returns `Nonempty` because no realization is canonical; the source-facing
producer theorems retain their explicit existential packages. The prescribed-field
layer uses a `ValuationSubring K`; its inclusion into `K`, valuation-ring structure, algebra
structure, and fraction-field instance are therefore the canonical mathlib ones rather than
extra chosen fields. `genericMap_toDvr` uses Mathlib's `FractionRing.algEquiv` directly to record
exactly how forgetting the prescribed field changes the source of the generic map. Chap28 keeps
three thin transparent source-compatibility abbrevs for its legacy names, while its checks use
the `Specializes` owners directly. These abbrevs add no proof unit and remain independent of the
topology leaves, which do not import the source chapters.

## Finite-Type Morphisms

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/FiniteType` | The project-level finite-type morphism condition and its pointwise/locally-finite-type specifications. | `Scheme.Hom.FiniteType`, `FiniteTypeAt`, `finiteType_iff`, and the finite-type spec bridges. |
| `Morphism/FiniteType/Compact` | Compactness of a scheme whose finite-type morphism targets the spectrum of a field. | `Scheme.Hom.compactSpace_of_finiteType_over_field`. |
| `Morphism/FiniteType/ResidueField` | Algebraicity of closed-point residue fields for schemes locally of finite type over a field. | `LocallyOfFiniteType.residueField_isAlgebraic_of_closedPoint`. |
| `Morphism/FiniteType/Operations` | Composition and base-change closure for finite-type morphisms. | `FiniteType.comp`, `FiniteType.pullback_fst`, and `FiniteType.pullback_snd`. |

Dependency direction:

```text
FiniteType -> FiniteType/Compact
FiniteType -> FiniteType/ResidueField
FiniteType -> FiniteType/Operations
```

## Quasi-Finite Generic Points

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/QuasiFinite/GenericPoints` | Generic-point residue-field hypotheses and quasi-finite local criteria. | `ResidueField.{finiteAt, algebraicAt}`, `GenericPoints.{finiteResidues, algebraicResidues, quasiFinite}`, and `QuasiFinite.at_of_*`. |

The pointwise residue-field conditions, generic-point quantifiers, and local quasi-finiteness
criteria use separate namespaces. This avoids source-shaped predicates such as
`GenericPointFiniteResidueFieldCondition` while preserving direct computation of every hypothesis.

## Affine Ideal-Power Comparisons

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Module/IdealPower/Basic` | The affine complement `Spec A ∖ V(I)`, its tilde-section modules, and their functorial maps. | `idealComplementOpens`, `idealComplementTildeSections`, and `idealComplementTildeSectionsMap`. |
| `Module/IdealPower/Cover` | Basic-open covers arising from explicit finite generator families. | `FiniteGeneratingFamily.basicOpen` and its containment and cover lemmas. |
| `Module/IdealPower/Comparison` | Linear gluing and sequential-colimit descent for a compatible stage system. | `IdealComplementStage`, `IdealComplementStage.IsLinear.stageMap`, and `IdealComplementStage.IsLinear.colimitMap`. |
| `Module/IdealPower/Hom` | Stagewise and colimit comparison maps from `Hom_A(I^n, M)`. | `idealPowerHomToComplementSectionsStageMap`, `idealPowerHomColimitToComplementSections`, computation, choice-independence, and module-naturality APIs. |
| `Module/IdealPower/Quotient` | The quotient counterpart using `M / M_n`, where `M_n` is annihilated by `I^n`. | `idealPowerQuotientHomToComplementSectionsStageMap`, `idealPowerQuotientHomColimitToComplementSections`, and their computation/naturality APIs. |
| `Module/IdealPower` | Convenience import for the complete affine ideal-power comparison family. | Default import when both Hom and quotient-Hom comparisons are needed. |

Dependency direction:

```text
Basic -> Cover -> Comparison
Comparison -> Hom
Comparison -> Quotient
Hom, Quotient -> IdealPower
```

Applications needing only affine complement sections should import
`Module/IdealPower/Basic`; applications with a fixed explicit generating family
should add `Module/IdealPower/Cover`; applications using the comparison maps
should import `Module/IdealPower/Hom` or `Module/IdealPower/Quotient`.  The
`Module/IdealPower` convenience module deliberately is not reexported from the
broad `ReasLib.AlgebraicGeometry` entry point.

## Structure-Sheaf Sections

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Spec/Stalk` | Narrow inverse-pair instances for Mathlib's canonical affine stalk equivalence. | `StructureSheaf.StalkIso.{homInvPair, invHomInvPair}`; these are reusable instance-search endpoints, not locally rebuilt scalar data. |
| `Spec/BasicOpen/Sections` | The canonical localization description of structure-sheaf sections on a principal open and its restriction naturality. | `Spec.BasicOpen.{sectionsIso, sectionsIso_algebraMap, sectionsIso_restriction}` and the narrowly scoped inverse-pair instances under `SectionsIso`. |
| `Module/Tilde/BasicOpen` | Semilinear localization descriptions of tilde sections on principal opens and affine stalks. | `tilde.{basicOpenIso, basicOpenIso_mkLinearMap, basicOpenIso_restriction, basicOpenIso_naturality, stalkIso, stalkIso_mkLinearMap, stalkIso_naturality}`; scalar compatibility is supplied by the shared `Spec` owners. |
| `../PresheafedSpace/Sections/Tensor` | Tensor and relative pushout comparisons for sections on intersections. | `PresheafedSpace.sectionTensorToIntersection`, `Hom.sectionPushoutToIntersection`, and scheme specializations. |
| `Morphism/AffineOpenPair/Sections` | The relative pushout comparison with its affine-target containment inputs bundled. | `CommonAffineTarget.sectionsComparison` and its surjectivity bridge. |

This leaf is independent of a separatedness hypothesis.  Separatedness and
affineness criteria that assert surjectivity of this map belong in morphism or
chapter application layers.

## Open Complements

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `OpenComplement/Discrete` | Discrete complements and Noetherian, at-most-one-dimensional complement stalks. | `Scheme.OpenComplement.{IsDiscrete, StalksNoetherianDimLEOne, stalk_condition, krullDim_stalk_le_one}`. |

The complement conditions are scheme-level predicates, so module and Picard
applications import this leaf rather than restating the relevant subtype
topology or stalk conditions.

## Module Local Properties

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Module/Coherent` | Coherence on locally Noetherian schemes and its finite-presentation/affine-section criteria. | `isCoherent_iff_isFinitePresentation`, `isCoherent_iff_isQuasicoherent_and_isFiniteType`, and canonical coherence instances. |
| `Module/AssociatedPoints` | Stalkwise exact-associated-prime points of a scheme module. | `Scheme.Modules.associatedPoints` and `mem_associatedPoints_iff`. |
| `Module/EmbeddedPoints` | Embedded associated points of a scheme module, via specialization among associated points. | `embeddedAssociatedAt`, `embeddedAssociatedPoints`, and their membership/emptiness APIs. |
| `AssociatedPoints` | Associated points of a scheme, specialized from its structure sheaf. | `Scheme.associatedPoints` and `Scheme.mem_associatedPoints_iff`. |
| `EmbeddedPoints` | Embedded points and embedded components of a scheme. | `embeddedPoint`, `embeddedPoints`, and `isEmbeddedComponent`. |
| `Module/Coherent/Tensor` | Tensor and internal-Hom closure of coherent modules. | `isCoherent_tensor` and `isCoherent_internalHom`. |
| `Module/ClosedImmersion` | The `Scheme.Modules` presentation bridge for the canonical scheme kernel ideal, kernel-annihilated coherent modules, and coherent pushforward. | `closedImmersionIdealSubobject`, its equality with `Scheme.Hom.kernelIdealSubobject`, `IsAnnihilatedByClosedImmersionIdeal`, and the coherent-pushforward equivalence. |
| `Module/Quasicoherent` | The quasicoherent full subcategory in Mathlib's `Scheme.Modules` category presentation and its canonical closure classes. | `Scheme.quasiCoherentModuleProperty`, `Scheme.QCoh`, and `QCoh.{inclusion, isWeakSerreClass, closedUnderColimitsOfShape}` are the generic owners. `Modules.{isQuasicoherent_colimit,isQuasicoherent_coproduct}` are discoverable domain bridges; generic full-subcategory infrastructure still supplies colimits and preservation instances without duplicate constructions. |
| `Module/Quasicoherent/Pushforward` | Generic restriction of ambient module pushforward along a map of quasicoherence properties, specialized to qcqs morphisms. | `Scheme.QCoh.preservesQuasiCoherent` names the minimal object-property premise; `pushforwardOf` and `pushforwardOf.inclusionIso` own the reusable restriction layer; `Scheme.QCoh.pushforward` together with `pushforward.{mapsTo, inclusionIso, idIso, compIso, congrIso}` supplies the qcqs specialization, its underlying-object/component computations, and coherence transport. |
| `Module/Pushforward/Coherence` | Ambient pseudofunctorial coherence for scheme-module pushforward, independent of quasi-coherence. | `Scheme.Modules.pushforwardComp.{associativity, left_unit, right_unit}` with `pushforwardCongr` transports categorical reassociation and identity paths. |
| `Module/Tilde/Adjunction` | The canonical comparison between associated modules and affine tilde sheafification. | `tilde.associatedFunctorIso` identifies the two left adjoints directly, while `tilde.adjunction_homEquiv_apply` exposes the source-facing global-sections formula. Mathlib's `tildeEquiv` carries the external `01IB` tag in this facade; definitionally trivial intermediate right-functor and adjunction aliases are kept private to the construction. |
| `Module/Tilde/Monoidal` | Canonical affine-tilde comparisons for the tensor unit, tensor products, tensor powers, symmetric powers, exterior powers, and internal Hom. | `tilde.Unit.{comparison, comparisonInv, comparisonIso}`, `tilde.Tensor.{adjointFun, adjointBilinear, adjoint, comparison, comparisonInv, comparisonInv_naturality, comparisonIsoOf, comparisonNatTrans, comparisonNatTrans_app, comparisonIsIso, comparisonNatIsoOf}`, `tilde.TensorPower.{comparison, comparison_zero, comparison_succ, comparisonInv, comparisonInv_naturality, comparisonIsoOf, comparisonNatTrans, comparisonIsIso, comparisonNatIsoOf}`, `tilde.SymmetricPower.{adjoint, comparison, comparisonInv, comparisonInv_naturality, comparisonIsoOf, comparisonNatTrans, comparisonIsIso, comparisonNatIsoOf}`, `tilde.ExteriorPower.{adjoint, comparison, comparisonInv, comparisonInv_naturality, comparisonIsoOf, comparisonNatTrans, comparisonIsIso, comparisonNatIsoOf}`, and `tilde.InternalHom.{adjointFun, adjoint, comparison, comparisonInv, comparisonInv_naturality, comparisonInv_naturality_left, comparisonIsoOf, naturality, naturality_left, natTrans, comparisonIsIso, natIsoOf, natTrans_isIso}`. Every comparison is a forward morphism defined from explicit section/adjunction data. While the invertibility proofs are deferred, the named `IsIso` results remain ordinary theorems and inverse/iso bridges require an explicit certificate; this prevents typeclass search from selecting inverse data through `sorryAx`. Finite presentation is required only by the internal-Hom invertibility producers, while inverse consumers ask only for the exact component or transformation certificate they use. The inverse-naturalness API is proposition-valued and adds no new selected data. The old global strong-monoidal facade is deliberately not installed here, so this leaf does not add coherence data beyond the comparison family. |
| `Module/Tilde/ChangeOfRings/GlobalSections` | Shared global-sections comparisons for affine change of rings. | `ModuleSpecΓ.pushforwardIso` and `tilde.ChangeOfRings.GlobalSections.pushforwardIso`. The latter reuses mathlib's canonical tilde/global-sections isomorphism, whose current implementation packages an inverse with `asIso`. |
| `Module/Tilde/ChangeOfRings/Pullback` | Choice-free pullback comparison, isolated from quasicoherent pushforward infrastructure. | `tilde.ChangeOfRings.Pullback.{adjunction, restrictAdjunction, iso}` and its mate computations. |
| `Module/Tilde/ChangeOfRings/Pushforward` | Quasicoherent affine pushforward and its restriction-of-scalars comparison. | `tilde.ChangeOfRings.Pushforward.{functor, compInclusionIso, sectionsIso, iso}` and its counit computations; the final iso inherits the lower mathlib tilde equivalence's `asIso` implementation. |
| `Topology/Stalk` | Pointwise topology of the canonical map from the spectrum of a scheme stalk. | `Scheme.mem_range_fromSpecStalk_iff`, the `[simp]` readout of Mathlib's `Scheme.range_fromSpecStalk`. |
| `Module/Tilde/ChangeOfRings` | Convenience import for both independent change-of-rings directions. | Import this root only when both pullback and pushforward are needed; otherwise import the corresponding leaf. |
| `Module/SchemeTheoreticSupport` | Annihilator-defined closed subschemes of finite-type quasi-coherent modules. | `IsSchemeTheoreticSupport`, its affine-annihilator criterion, and `moduleSupport_eq_of_isSchemeTheoreticSupport`. |
| `Module/Monoidal` | The canonical scheme specialization of the commutative-ringed-site monoidal, symmetric, and closed module structures. | `Scheme.Modules.instMonoidalCategory`, `instSymmetricCategory`, and `instMonoidalClosed`; Chapter 31 and new callers use the inferred category-level instances. |
| `Module/Invertible/Basic` | The standard tensor-invertible object property for scheme modules, plus named bridges to the definitionally equal ringed-space presentation. | `Invertible`, `Invertible.tensorRight_isEquivalence`, `Invertible.ofTensorRightIsEquivalence`, `Invertible.unit_invertible`, `RingedSpaceIsInvertible`, and `Invertible.ringedSpaceIsInvertible`. |
| `Module/Invertible/Pullback` | Pullback stability of canonical invertibility. | `Invertible.pullback` and the reusable `pullback_isInvertible` instance. |
| `Module/Invertible/Power` | Nonnegative tensor powers and their invertibility closure. | `RingedSpace.TensorPower.sheaf`, its `zero`/`succ`/`one` API, and `instInvertibleTensorPower`. |
| `Module/Invertible/Structure` | Thin compatibility/recall leaf for canonical invertibility; it deliberately owns no existential monoidal wrapper. | Direct `#check` surface for `Invertible`, its tensor-right bridge, and the canonical scheme monoidal instance. |
| `Module/Ample` | Absolute ampleness via affine nonvanishing opens of positive tensor powers, exposed both as an instance-facing class and as an object property. | `IsAmple`, `isAmpleObject`, `HasAmpleInvertibleModule`, and `Invertible.nonvanishingOpen`. |
| `Module/Picard` | Thin scheme specialization of the generic monoidal Picard group; it uses the standard `isInvertibleObject` property directly and introduces no scheme-only witness wrapper. | `Scheme.PicardGroup`, `Scheme.Modules.picardClass`, `Scheme.PicardGroup.repr`, `reprPicardClassIso`, and `picardClass_eq_iff`. |
| `Module/Picard/Pullback` | Pullback of invertible scheme modules and the induced contravariant additive homomorphism on Picard groups. It reuses the sole preservation instance from `Module/Invertible/Pullback`. | `Scheme.Hom.picardPullbackClass`, `picardPullback`, `picardPullback_apply_class`, `picardPullback_id`, `picardPullback_comp`, and their `_apply` forms. |
| `Module/Picard/OpenComplement` | Extension of invertible modules and Picard classes across discrete one-dimensional open complements. | `Scheme.OpenComplement.exists_invertibleModule_sectionNonvanishingOpen` and `picardPullback_surjective`. |
| `Module/Picard/FiniteDescent` | Descent of invertible modules along a finite morphism that is an isomorphism away from a discrete complement. | `Scheme.Hom.FiniteDescent.existsInvertiblePullback`. |
| `Module/Picard/ClosedCover` | Support, restriction, and section compatibility for invertible modules on finite closed covers. | `Scheme.Modules.ClosedCover.{support, restrict, sectionCompatible, existsInvertibleModule, existsInvertibleModuleWithSection}`. |
| `Module/Cohomology` | Functorial module-valued cohomology on an open subset and over the global-section ring, with object-level and underlying-sheaf views. | `moduleCohomologyAtOpen`, `Scheme.Modules.cohomologyFunctor`, `Scheme.Modules.cohomology`, and their forgetful comparison theorems. |
| `Module/Cohomology/GlobalSections` | Restriction of the canonical global-section action along an explicitly supplied affine-base morphism, with a numerical projection that hides the morphism-dependent scalar action. | `Scheme.Hom.cohomologyFunctor`, `Scheme.Hom.cohomology`, `Scheme.Hom.cohomology_forget`, and `Scheme.Hom.cohomologyFinrank`. |
| `Module/Cohomology/Proper` | Finite generation of coherent cohomology over a Noetherian affine base under a proper morphism. | `Scheme.Hom.cohomologyFinite`. |
| `Module/Cohomology/EulerCharacteristic` | The proper-over-a-field Euler characteristic of a coherent scheme module. | `Scheme.Hom.eulerCharacteristic` and `eulerCharacteristic_def`. |
| `Module/ExternalTensor` | The external tensor product of two scheme modules on a fiber product. | `Scheme.Modules.externalTensorProduct`. |
| `Module/Intersection/Twist` | Pullback tensor twists of invertible modules on closed subschemes and their proper-base Euler characteristics. | `Scheme.Modules.Intersection.pullbackTensorTwist` and `eulerCharacteristic`, reusing `Scheme.Hom.eulerCharacteristic` instead of rebuilding cohomology scalar instances. |
| `Module/Intersection/Number` | Numerical-polynomial and finite-difference intersection numbers of invertible module families. | `Scheme.Modules.Intersection.number`, `lineNumber`, and `selfNumber`, without caller-supplied cohomology module families. |
| `Module/Intersection/Degree` | Degree of a closed subscheme with respect to an invertible module. | `Scheme.Modules.Intersection.degree`. |
| `Module/Intersection/Whole` | Bottom-ideal whole-scheme specialization using the canonical monoidal instance of every scheme module category. | `Intersection.topologicalKrullDim_bot_eq` and `wholeDegree`; no transported alternate tensor structure is exposed. |
| `Module/Intersection` | Convenience import for the complete closed-subscheme intersection API. | Default import for applications combining twists and intersection numbers. |
| `Module/Sections` | Additive global sections, scalar restriction on global and open module sections, their unit-induced pullback map, and compatible-section reconstruction. | `globalSections`, `globalSectionsMap`, `globalSectionsModule`, `Scheme.Hom.globalSectionsModule`, `sectionsModule`, `sectionsModule_isScalarTower`, `globalSectionsPullback`, and `sectionsPullback`. |
| `Module/Sections/Composition` | Composition comparison for pullback maps on module global sections. | `globalSectionsPullbackComp` and `globalSectionsPullback_comp`. |
| `Module/Limit/GlobalSections` | The over-category global-sections diagram and colimit comparison for pullback modules at a scheme limit. | `limitPullbackModuleGlobalSectionsDiagram`, `limitPullbackModuleGlobalSectionsColimitMap`, and its isomorphism criterion. |
| `Module/Sections/Open` | Restriction of module global sections to an open subscheme. | `globalSectionsRestrict` and `globalSectionsRestrict_naturality`. |
| `Module/Flat` | Pointwise and global relative flatness of scheme modules. | `flatOverAt`, `flatOver`, and their pointwise bridge. |
| `Module/Flat/Cover` | Affine-section and open-cover criteria for relative flatness. | `relativeModuleOver`, `flatOnAffineOpenPair`, `FlatOpenCover`, `FlatAffineOpenCover`, and the four localization bridges. |
| `Module/TensorPower` | Integral tensor powers and twists of invertible scheme modules. | `tensorPowerInt` and `twistByTensorPower`. |
| `Module/TensorPower/Multi` | Ordered finite-family tensor twists and their coherence statement. | `TensorPower.multiTwist` and `TensorPower.isCoherent_multiTwist`. |
| `Module/TensorPower/Sections` | Transparent direct-sum carriers for degree-zero cohomology of integral tensor powers and their truncated twists. | `TensorPower.gradedSections` and `TensorPower.twistedSectionsFrom`; standard `DirectSum` inclusions and additive APIs remain available. |
| `Module/Depth` | The finite-stalk bridge and depth/`(S_k)` conditions for coherent scheme modules. | `hasFiniteStalks_of_isFinitePresentation`, `hasDepthAt`, and `satisfiesSerreConditionS`. |
| `Module/CohenMacaulay` | Cohen-Macaulay coherent scheme modules and their stalkwise Serre-condition criteria. | `CohenMacaulay`, `CohenMacaulay.stalk`, and the two `cohenMacaulay_iff_*` bridges. |
| `Depth` | The structure-sheaf specialization of the scheme-module depth API. | `Scheme.hasDepthAt`, `Scheme.satisfiesSerreConditionS`, and structure-sheaf comparisons. |
| `Module/FiniteLocallyFree/Affine` | Affine comparisons between an `R`-module and its associated module sheaf. | `tilde_isFiniteType_iff_module_finite`, `tilde_isFinitePresentation_iff_module_finitePresentation`, and the flat/local-free comparisons. |
| `Module/FiniteLocallyFree/Rank` | Scheme specialization of generic finite-local-rank predicates, including pullback stability. | `Scheme.Modules.IsFiniteLocallyFree`, `Scheme.Modules.IsFiniteLocallyFreeOfRank`, `isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank`, `pullback_isFiniteLocallyFreeOfRank`, and `pullback_isFiniteLocallyFree`. |
| `Module/FiberRank` | The scheme spelling of fibers over residue fields and their ranks. | `fiber`, `fiberFinrank`, `fiberRank`, and `IsFiberRankLocallyConstant`. |
| `Module/FiniteLocallyFree/Conditions` | The scheme-level conjunction classes used by the finite-local-freeness criterion. | `FinitePresentationFlat`, `FinitePresentationStalkwiseFree`, `LocallyFreeFiniteType`, and `FiniteTypeStalkwiseFreeRankLocallyConstant`. |
| `Module/FiniteLocallyFree/TFAE` | The quasi-coherent finite-local-freeness criterion. | `finiteLocallyFree_tfae` and the four `_iff_isFiniteLocallyFree` bridges. |
| `Module/FiniteLocallyFree/Reduced` | The reduced-scheme refinement of the criterion. | `FiniteTypeRankLocallyConstant` and `finiteTypeRankLocallyConstant_iff_isFiniteLocallyFree_of_isReduced`. |
| `Module/FiniteLocallyFree` | Convenience import for all finite-local-freeness leaves. | Default import for applications using several criteria. |
| `Module/LocallyProjective/Basic` | Local projectivity via affine-open sections. | `IsLocallyProjective`, `projective_sections`, and `isLocallyProjective_iff`. |
| `Module/LocallyProjective/Affine` | Affine-cover and affine-scheme tests for local projectivity. | `isLocallyProjective_iff_exists_affineOpenCover_projectiveSections` and `tilde_isLocallyProjective_iff_module_projective`. |
| `Module/LocallyProjective/Pullback` | Pullback stability of locally projective quasi-coherent modules. | `IsLocallyProjective.pullback`. |
| `Module/LocallyProjective` | Convenience import for all local-projectivity leaves. | Default import for applications using its criteria and pullback theorem. |

Dependency direction:

```text
RingedSpace/Module/StalkwiseFree
RingTheory/Ideal/AssociatedPrime/Module, RingedSpace/Module/Stalk -> Module/AssociatedPoints -> AssociatedPoints
Module/AssociatedPoints -> Module/EmbeddedPoints
AssociatedPoints, Module/EmbeddedPoints -> EmbeddedPoints
RingedSpace/Module/Sections/Basic -> Module/Sections
Module/Sections -> Module/Sections/Composition
Module/Sections/Composition -> Module/Limit/GlobalSections
Module/Sections -> Module/Sections/Open
Module/Flat, Module/Sections -> Module/Flat/Cover
RingedSpace/Module/Derived/Cohomology -> Module/Cohomology
Module/Cohomology, Scheme/GlobalSections -> Module/Cohomology/GlobalSections
Module/Cohomology, Module/Coherent, Mathlib Proper -> Module/Cohomology/Proper
Module/Cohomology/Proper, Module/Cohomology/GlobalSections -> Module/Cohomology/EulerCharacteristic
Module/Monoidal, AlgebraicGeometry/Pullbacks -> Module/ExternalTensor
Module/Monoidal, Algebra/Category/ModuleCat/Sheaf/Picard -> Module/Picard
Module/Picard, Module/Invertible/Pullback -> Module/Picard/Pullback
OpenComplement/Discrete, Module/Ample -> Module/Picard/OpenComplement
OpenComplement/Discrete, Module/Ample -> Module/Picard/FiniteDescent
Module/Ample -> Module/Picard/ClosedCover
Module/Cohomology, Module/TensorPower -> Module/TensorPower/Sections
Module/TensorPower, ClosedSubscheme/Proper, Module/Cohomology/Proper -> Module/Intersection/Twist
Module/TensorPower, Module/Coherent -> Module/TensorPower/Multi
Module/Intersection/Twist -> Module/Intersection/Number -> Module/Intersection/Degree
Module/Intersection/Degree -> Module/Intersection/Whole -> Module/Intersection
Module/Monoidal -> Module/Invertible/Basic -> Module/Invertible/Pullback
Module/Invertible/Basic -> Module/Invertible/Power -> Module/Ample
Module/Invertible/Basic -> Module/Invertible/Structure
Module/Invertible/Basic -> Module/TensorPower
LocallyRingedSpace/Module/Basic -> LocallyRingedSpace/Module/Depth
LocallyRingedSpace/Module/Basic -> LocallyRingedSpace/Module/FiberRank -> Module/FiberRank
Module/Coherent, LocallyRingedSpace/Module/Depth -> Module/Depth -> Depth
RingedSpace/Module/ClosedImmersion/Scheme, Module/Coherent -> Module/ClosedImmersion
Mathlib/Modules/Sheaf -> Module/Pushforward/Coherence
Module/Quasicoherent, Module/Pushforward/Coherence, CategoryTheory/ObjectProperty/FullSubcategory/Restriction -> Module/Quasicoherent/Pushforward
Mathlib/Modules/Tilde -> Module/Tilde/ChangeOfRings/GlobalSections
Module/Tilde/ChangeOfRings/GlobalSections -> Module/Tilde/ChangeOfRings/Pullback
Module/Tilde/ChangeOfRings/GlobalSections, Module/Quasicoherent/Pushforward -> Module/Tilde/ChangeOfRings/Pushforward
Module/Tilde/ChangeOfRings/{Pullback,Pushforward} -> Module/Tilde/ChangeOfRings
Module/Monoidal, Module/Tilde/Adjunction, Module/TopSections, ModuleCat/Sheaf/RingedSite/Tensor/Sections -> Module/Tilde/Monoidal
LocallyRingedSpace/Module/CohenMacaulay, Module/Depth -> Module/CohenMacaulay
StalkwiseFree, Module/FiberRank -> FiniteLocallyFree/Conditions -> TFAE -> Reduced
RingedSite/Rank -> FiniteLocallyFree/Rank -> FiniteLocallyFree/Conditions
Affine, Conditions, TFAE, Reduced -> FiniteLocallyFree
LocallyProjective/Basic -> Affine -> Pullback -> LocallyProjective
```

The stalkwise-free condition, finite-stalk condition, and named fiber-rank function deliberately
live below the scheme layer. Scheme leaves add only the locally Noetherian, coherence,
quasi-coherence, affine-open, and reducedness hypotheses intrinsic to their statements.
Applications should import `TFAE` instead of unpacking its list directly, and use the named iff
bridges for routine transport.

## Relative Ampleness and Quasi-Projectivity

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Module/Ample/Relative` | Relative ampleness of a scheme module over a quasi-compact morphism. | `RelativelyAmple`, its `instInvertible`/`instQuasiCompact` projections, `isAmpleOnAffineOpen`, `IsAmpleOnBasePreimage`, and the separatedness APIs. The older separate `(U, hU)` readout remains a compatibility bridge. |
| `Module/Ample/Choice` | Proof projections from membership in the canonical ample-invertible object property; no monoidal structure or module datum is chosen here. | `Scheme.Modules.isAmpleObject.invertible` and `isAmple`. |
| `Module/Ample/RelativeVery` | Projective-bundle presentations of relatively very ample modules. | `RelativelyVeryAmple`, its `instInvertible` projection, the explicit-proof compatibility bridges `projectiveBundleTautologicalQuotient`/`projectiveBundleTautologicalSheaf` to the chosen projective-bundle identity quotient, `RelativelyVeryAmplePresentation`, and `relativelyAmple_of_quasiCompact`. |
| `Module/Ample/Family` | Indexed families of invertible scheme modules with affine nonvanishing neighborhoods. | `AffineNonvanishingFamily`, `AmpleFamily`, and the constant-family bridges. |
| `Morphism/Projective/QuasiProjective` | Quasi-projective, H-quasi-projective, and locally quasi-projective morphisms. | The three property classes, their presentation APIs over bundled affine opens, the `AffineLocalProjectiveSpacePresentation.iff_unbundled` compatibility bridge, and their separatedness/finite-type projections. |
| `Morphism/Projective/Constructors` | Thin constructors from closed-immersion presentations and open-cover data. | `Projective.of_presentation`, `Projective.of_closedImmersion`, `HProjective.of_presentation`, `HProjective.of_closedImmersion`, and `LocallyProjective.of_openCover`; all consume the canonical presentation owners without introducing new witness packages. |
| `Morphism/Projective` | Convenience import for projective and quasi-projective morphisms. | Default import when both projective and quasi-projective APIs are used. |

Dependency direction:

```text
Module/Ample -> Module/Ample/Family
Module/Ample -> Module/Ample/Relative -> Module/Ample/RelativeVery
Module/Ample/Relative -> Module/Ample/Choice
Module/Ample/Relative, ProjectiveSpace/Basic, Morphism/FiniteType
  -> Morphism/Projective/QuasiProjective -> Morphism/Projective
```

The module-side and morphism-side owners are deliberately separate: relative ampleness takes both
a morphism and a module, while quasi-projectivity is a property of a morphism that merely asserts
the existence of such a module.  Very ampleness depends on the neutral projective-bundle owner,
not on a Chapter 31 compatibility entry.

## Finite Locally Free Morphisms

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/FiniteLocallyFree/Basic` | Affine morphisms whose pushforward structure sheaf is finite locally free. | `IsFiniteLocallyFree`, `IsFiniteLocallyFreeOfRank`, and `Scheme.Hom.pushforwardStructureSheafModule`. |
| `Morphism/FiniteLocallyFree/Operations` | Characterization, composition, base change, and constant-rank decomposition. | `finiteLocallyFree_iff_isFinite_and_flat_and_locallyOfFinitePresentation`, `IsFiniteLocallyFree.comp`, `IsFiniteLocallyFree.pullback_snd`, and `exists_clopen_degree_decomposition_of_isFiniteLocallyFree`. |
| `Morphism/FiniteLocallyFree` | Convenience import for the complete scheme-morphism API. | Default import for applications combining the property with operations. |
| `RingTheory/FiniteFree` | The affine-local ring-map property below the scheme layer. | `RingHom.FiniteFree`. |

Dependency direction:

```text
RingTheory/FiniteFree, ringed-site finite-local-freeness -> Morphism/FiniteLocallyFree/Basic
Basic, Flat, FinitePresentation/Operations, LocallyOfType -> Operations -> FiniteLocallyFree
```

Applications should use `RingHom.FiniteFree` for an affine ring map and
`IsFiniteLocallyFree` for a scheme morphism.  The older `ringHomFiniteFree` spelling is retained
only as a compatibility bridge at the scheme boundary.

## Flatness On Open Covers

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/Flat` | Pointwise presentation of mathlib's canonical flat morphism property. | `Scheme.Hom.flatAt` and `flat_iff_forall_flatAt`. |
| `Morphism/Flat/Cover` | Affine-section and open-cover criteria for flat scheme morphisms. | `FlatOpenCover`, `FlatAffineOpenCover`, the three flatness characterizations, and `flat_resLE_of_flat`. |

Dependency direction:

```text
Morphism/Flat -> Morphism/Flat/Cover
```

The basic owner deliberately remains the direct bridge to mathlib's `Flat`; the cover leaf carries
only the explicit cover data needed by descent and localization arguments.  This separation lets
users who only reason stalkwise avoid importing a universe-polymorphic cover package, while users
constructing local witnesses can retain those chosen covers as reusable data.

## Topological Morphism Properties

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/Submersive` | Quotient-map and universally quotient-map scheme morphisms. | `Submersive`, `UniversallySubmersive`, their quotient-map characterizations, composition, and base-change APIs. |
| `Morphism/UniversalHomeomorphism` | Universally homeomorphic scheme morphisms. | `UniversalHomeomorphism`, its underlying-space criterion, composition, and base-change APIs. |
| `Morphism/UniversalHomeomorphism/Properties` | Integral, universally-injective, and surjective characterizations. | `UniversalHomeomorphism.{isIntegralHom, universallyInjective, surjective}` and the converse constructor. |
| `Morphism/UniversalHomeomorphism/Radicial` | Radicial and residue-field consequences of universal homeomorphisms. | `UniversalHomeomorphism.radicial` and `residueField_isPurelyInseparable`. |

Both leaves use `MorphismProperty.universally` rather than encoding pullback data in a
chapter-specific structure.  Consumers that only need quotient-map descent should import
`Morphism/Submersive`; universal-homeomorphism arguments should retain the separate, stronger
leaf, then select `Properties` or `Radicial` only when an algebraic or residue-field consequence
is needed.

Dependency direction:

```text
Morphism/UniversalHomeomorphism -> UniversalHomeomorphism/Properties
Morphism/UniversalHomeomorphism/Properties, Morphism/Radicial -> UniversalHomeomorphism/Radicial
```

## Regular Immersions

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/RegularImmersion` | Regularity conditions for closed immersions and immersions. | `IsRegularClosedImmersion`, `IsKoszulRegularClosedImmersion`, `IsH1RegularClosedImmersion`, `IsQuasiRegularClosedImmersion`, and the corresponding local immersion classes. |

The ringed-space ideal-sheaf predicates live in `RingedSpace/Module/Regularity`; this scheme
leaf adds only the closed-immersion ideal and the local-open presentation appropriate to scheme
morphisms.  It intentionally does not duplicate sectionwise or stalkwise ideal constructions.

## Unramified, Etale, and Smooth Morphisms

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/Unramified/Basic` | Global unramified and G-unramified scheme morphisms. | `Unramified`, `GUnramified`, and their finite-type/presentation characterizations. |
| `Morphism/Unramified/Local` | Local-ring forms and quasi-finiteness consequences. | `UnramifiedAt`, `GUnramifiedAt`, `quasiFiniteAt_of_unramifiedAt`, and `Unramified.locallyQuasiFinite`. |
| `Morphism/Unramified` | Convenience import for global and local unramified APIs. | Default import when an argument crosses between global and stalk-local forms. |
| `Morphism/Etale/Basic` | The local-ring formulation of Mathlib's global etale property. | `EtaleAt`, `etaleAt_iff`, and `etale_iff_forall_etaleAt`. |
| `Morphism/Etale/Smooth` | Pointwise smoothness and the smooth-unramified etale criterion. | `SmoothAt`, `SmoothAt.of_etaleAt`, and `etaleAt_iff_smoothAt_and_unramifiedAt`. |
| `Morphism/Etale` | Convenience import for the complete pointwise etale/smooth API. | Default import for etale-locus and smooth-locus arguments. |

Dependency direction:

```text
FormallyUnramified, FinitePresentation -> Unramified/Basic -> Unramified/Local -> Unramified
Mathlib Etale -> Etale/Basic
Etale/Basic, Mathlib Smooth, Unramified -> Etale/Smooth -> Etale
```

`Etale` and `Smooth` themselves remain Mathlib owners.  These leaves add only the stalk-local
view and the bridges that downstream locus and fibre arguments repeatedly need; no shared leaf
imports a Chapter 29 declaration.

## Quasi-Affine Morphisms

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/QuasiAffine/Basic` | The affine-target-local quasi-affine morphism predicate. | `QuasiAffineHom`, its two unfolding lemmas, `isSeparated`, and `quasiCompact`. |
| `Morphism/QuasiAffine/Operations` | Composition, base change, immersion, affine-source, and over-a-base operations. | `QuasiAffineHom.comp`, `baseChange`, and the construction criteria. |
| `Morphism/QuasiAffine/Ample` | The structure-sheaf relative-ampleness criterion and finite-type bridge. | `quasiAffineHom_iff_structureSheaf_relativelyAmple` and `quasiProjective_of_finiteType`. |
| `Morphism/QuasiAffine` | Convenience import for the complete quasi-affine API. | Default import when an argument uses both operations and ampleness. |

Dependency direction:

```text
Mathlib QuasiAffine -> Basic -> Operations
Basic, Module/Ample/Relative, Projective/QuasiProjective -> Ample
Basic, Operations, Ample -> QuasiAffine
```

The basic predicate is a thin specialization of Mathlib's `targetAffineLocally`; the shared layer
adds only the scheme-morphism operations and bridges routinely needed by later relative-ampleness
and quasi-projectivity arguments.  Presentation-heavy affine-cover equivalences remain separate
chapter-level statements until they have a neutral relative-spectrum owner.

## Finite Presentation Over A Base

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/FinitePresentation/Over` | The full subcategory of schemes of finite presentation over a fixed base. | `finitePresentationOverProperty`, `FinitePresentationOver`, `FinitePresentationOver.baseChange`, and its canonical finite-presentation instance. |
| `Morphism/FinitePresentation/Over/Concrete` | Concrete `Over` views of finite-presentation-over base changes and restrictions. | `baseChangeOverObject`, `restrictOverObject`, and `underlyingHom`. |
| `Morphism/FinitePresentation/IsoOverOpen` | Finite-presentation morphisms that are isomorphisms over a chosen open. | `FinitePresentationIsoOverOpen` and its pullback functor. |
| `Morphism/FinitePresentation/IsoOverOpen/BaseChange` | Arbitrary base change and open restriction for the isomorphism-over-open property, both as propositions and full-subcategory functors. | `Scheme.Hom.isIso_restrict_pullback_snd`, `isFinitePresentationIsoOverOpen_pullback_snd`, `FinitePresentationIsoOverOpen.baseChange`, `restrict`, and `baseChangeRestrict`. |
| `Morphism/FinitePresentation/All` | Convenience import for all finite-presentation morphism layers. | Default import for applications using both basic finite-presentation and relative-over-open APIs. |

This leaf builds on the generic `MorphismProperty.overObj` owner rather than duplicating a slice
subcategory structure. Its `baseChange` functor packages the common object-property proof once,
so applications can transport finite-presentation-over hypotheses without rebuilding a full
subcategory lift.

The basic `FinitePresentation` leaf remains below these relative categories. The `All` leaf is the
intentional convenience boundary: importing it is appropriate for approximation and gluing
arguments, while direct consumers of only the global morphism property can retain the lighter
basic leaf. `IsoOverOpen/BaseChange` is the direct import for arbitrary base change: it does not
assume that the base-change morphism is an isomorphism on the chosen open. Its categorical
`baseChange`, `restrict`, and `baseChangeRestrict` API packages the property proofs once and
provides inclusion and object/morphism computation isomorphisms for downstream use.

## Relative Tangent Spaces

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/TangentSpace/Basic` | The derivation model of relative tangent spaces at scheme points. | `relativeTangentSpaceAt`, `tangentSpaceAt`, `tangentSpaceAt_def`, and the canonical residue-field module instance. |
| `Morphism/TangentSpace/EmbeddingDimension` | Embedding dimension of a scheme locally of finite type over a field. | `embeddingDimensionAt`, `embeddingDimensionAt_eq_finrank_cotangentSpace`, and `embeddingDimensionAt_eq_spanFinrank`. |
| `Morphism/TangentSpace` | Convenience import for the complete tangent-space API. | Default import for arguments using both tangent spaces and embedding dimension. |

The relative tangent-space owner is deliberately defined directly through derivations on stalks,
while fiber comparisons and Kähler-dual constructions remain separate higher layers. This keeps
the basic type and its scalar action available without importing any particular comparison proof
or presentation construction.

## Characteristic And Frobenius

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Characteristic` | Sectionwise characteristic of affine schemes. | `Scheme.charP_opens_spec`. |
| `Morphism/Characteristic` | Transfer of sectionwise characteristic along a scheme morphism. | `Scheme.Hom.charP_opens_of_target`. |
| `FieldValuedPoint` | Field-valued points with variable source field, postcomposition functors, domination in `Over X`, their functorial equivalence classes, and canonical smallest residue-field representatives. The source-facing quotient uses the kernel of the image map as its stable representation; proposition-valued bridges identify its common-extension relation with Mathlib's `Zigzag` and `ConnectedComponents` relation without introducing a second concrete quotient owner. Terminal-representative predicates remain proposition-valued; concrete fixed-image objects and isomorphisms are explicit `ImageFiber` data with Mathlib `IsTerminal` certificates. | `Scheme.FieldValuedPoint.{homMk, schemeHom, fieldHom, fieldHom.specMap, fieldHom.id, fieldHom.comp, schemeHom_fac, toOver, toOverFullyFaithful, toOver_obj, toOver_map, map, mapHom, mapHom_hom, mapFunctor, mapFunctor_faithful, mapFunctor.comp_toOver, mapFunctor.mapId_eq, mapFunctor.mapComp_eq, action, toOverNatTrans, image_map, image_eq_of_hom, image_eq_of_dominates, map_id, map_comp, Dominates.refl, Dominates.trans, Dominates.equivalent, Factorization.map, Factorization.map_hom, CommonExtension, CommonExtension.point, CommonExtension.left, CommonExtension.right, CommonExtension.ofFactorization, CommonExtension.refl, CommonExtension.symm, CommonExtension.map, CommonExtension.map_point, CommonExtension.map_left, CommonExtension.map_right, Equivalent, Equivalent.refl, Equivalent.symm, Equivalent.trans, Equivalent.map, equivalent_iff_zigzag, connectedComponents_mk_eq_iff, equivalent_map_iff, imageFiberProperty, ImageFiber, ImageFiber.map, ImageFiber.map_obj_obj, ImageFiber.map_map_hom, ImageFiber.mapResidueFactor, ImageFiber.mapResidueFactor_hom, ImageFiber.mapResidueFactor_eq_factor, inImageFiber, residuePointInFiber, ImageFiber.factor, equivalentSetoid_rel_iff, Classes.map, Classes.map_congr, Classes.map_mk, Classes.map_id, Classes.map_comp, classToPoint_map, classesEquiv, classesEquiv_naturality, residuePoint, residuePoint_map_fac, residuePoint.mapFactor, factorToResiduePoint, factorToResiduePoint.map, factorToResiduePoint.schemeHom_map, factorToResiduePoint.map_eq_factor, toResiduePoint_comp, residuePoint_isSmallest, isSmallest_iff_isTerminalRepresentative, isTerminalRepresentative_iff, ImageFiber.terminalIso}`. |
| `Morphism/ResidueField` | Canonical residue-field algebras of scheme morphisms and affine-field targets. | `Scheme.Hom.residueFieldAlgebra`, `Scheme.Hom.ResidueField.{algebraOfSpec, mapOfSpec}`, and the bundled consumers that retain the inducing map. |
| `Morphism/PointsOver` | Ordinary point fibers of a scheme morphism, with induced residue-field maps and algebras. | `Scheme.Hom.pointsOver`, `PointsOver.map_eq`, `residueFieldMap`, and `residueFieldAlgebra`. |
| `Morphism/ResidueField/Extension` | Finiteness and algebraicity conditions on residue-field extensions. | `closedPointImage`, `HasFiniteResidueFieldExtension`, and `HasAlgebraicResidueFieldExtensions`. |
| `Morphism/ResidueField/Over` | Isomorphism of residue-field-valued points over a common base. | `IsomorphicResidueFieldPointsOver`. |
| `Morphism/Fiber/ResidueField` | The residue-field scalar action at a point of a residue-field fibre. | `Scheme.Hom.fiberResidueFieldAlgebra`. |
| `Morphism/Fiber/Stalk` | The stalk at the distinguished point of a fibre, its residue-field maps, and induced scalar towers. | `fiberStalkAt`, `fiberBaseResidueFieldToStalk`, and `fiberStalkToSourceResidueField`. |
| `Morphism/Fiber/Composition` | The canonical map from a composite fibre to the intermediate fibre. | `compFiberToBaseFiber` and its two projection formulas. |
| `Differentials/Comparison` | Sectionwise specifications for pullback and transitivity maps of relative differentials. | `pullbackRelativeDifferentialsMapSpec`, `relativeDifferentialsTransitivityProjectionSpec`, and `relativeDifferentialsTransitivityMapSpecs`. |
| `Differentials/Frobenius` | Relative-Frobenius comparison on relative differentials. | `Scheme.Hom.relativeFrobeniusDifferentialComparison`, its sectionwise specification, and its `IsIso` instance. |
| `Morphism/Radicial` | Radicial morphisms and their universally-injective bridge. | `Radicial`, `Radicial.injective`, and `radicial_iff_universallyInjective`. |
| `Frobenius/Absolute` | Absolute Frobenius, its sectionwise model, and its naturality square. | `absoluteFrobenius`, `absoluteFrobenius_appLE`, and `absoluteFrobenius_commSq`. |
| `Frobenius/Relative` | Frobenius twists and relative Frobenius. | `relativeFrobeniusTarget`, `relativeFrobenius`, and its projection computations. |
| `Frobenius/Naturality` | Maps between Frobenius twists. | `relativeFrobeniusTargetMap` and `relativeFrobeniusToTarget_commSq`. |
| `Frobenius/Properties` | Standard absolute/relative Frobenius property instances. | Universal-homeomorphism, integral, purely-inseparable, and finite instances. |
| `Frobenius/Iteration` | Absolute-Frobenius powers and their naturality. | `absoluteFrobeniusPow`, `absoluteFrobeniusPow_add`, and `Hom.absoluteFrobeniusPow_comm`. |
| `Frobenius/Twist` | Base changes along absolute-Frobenius powers. | `frobeniusPowerTwistFunctor`, `pPowerTwist`, and `pPowerTwistSuccIso`. |
| `Frobenius/IteratedRelative` | Iterated relative Frobenius, composition formulas, and naturality. | `iteratedRelativeFrobenius`, `successiveRelativeFrobeniusStep`, and `iteratedRelativeFrobenius_commSq`. |
| `Frobenius` | Convenience import for the complete basic Frobenius API, including relative differentials. | Default import for arguments using several Frobenius layers. |

Dependency direction:

```text
Characteristic -> Frobenius/Absolute
Morphism/Characteristic, Frobenius/Absolute -> Frobenius/Relative
Relative -> Naturality
Mathlib/ResidueField -> FieldValuedPoint
FieldValuedPoint -> Topology/DiscreteValuation
Topology/Valuation -> Topology/DiscreteValuation -> Morphism/ValuativeCriterion/DVR/Realization
Morphism/ValuativeCriterion/DVR/GenericPoint -> Morphism/ValuativeCriterion/DVR/Realization
ResidueField -> ResidueField/Extension, ResidueField/Over, Fiber/ResidueField
Fiber/ResidueField -> Fiber/Composition, Fiber/Stalk
Fiber/Composition, FiberDimension -> FiberDimension/Operations
FiberDimension -> RelativeDimension -> RelativeDimension/Operations, RelativeDimension/QuasiFinite
ResidueField, UniversalHomeomorphism, Relative -> Properties
Absolute -> Iteration -> Twist -> IteratedRelative
Absolute, Relative, Naturality, Properties, Iteration, Twist, IteratedRelative -> Frobenius
Relative, Differentials/Comparison -> Differentials/Frobenius -> Frobenius
```

The characteristic leaves intentionally sit below the Frobenius construction: they are also the
right owners for positive-characteristic arguments that never form a Frobenius morphism.  The
residue-field algebra is a canonical typeclass instance; injectivity is deliberately exposed as
`Radicial.injective` rather than an invalid instance because `Function.Injective f` is a
proposition, not a typeclass.

## Generic Points And Components

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `GenericPoints` | Canonical generic points of irreducible components and the source-facing notation. | `genericPoints` and `X⁰`. |
| `GenericPoints/FiniteComponents` | Finiteness of irreducible components on quasi-compact opens. | `HasFiniteIrreducibleComponentsOnCompactOpens` and `instFiniteIrreducibleComponentsCompactOpens`. |
| `GenericPoints/Coproduct` | The coproduct of generic-point residue-field spectra and its descent map to the source scheme. | `genericPointSpectrumCoproduct`, `genericPointSpectrumCoproductTo`, and its coproduct-leg computation. |
| `GenericPoints/Coproduct/FiniteComponents` | Quasi-compactness and quasi-separatedness of the generic-point coproduct map from component finiteness. | `GenericPointCoproduct.FiniteComponents.{genericPointsQuasiCompact, genericPointsQuasiSeparated}`. |
| `GenericPoints/Normalization` | Absolute normalization through the generic-point residue-field coproduct. | `Scheme.normalization`, `Scheme.normalizationTo`, and their relative-normalization computations. |
| `OverField/Normalization/GenericPoints` | Normalization prerequisites for schemes locally of finite type over a field. | `SchemeOverField.Normalization.instFiniteComponents`, `instCoproductQuasiCompact`, and the parallel reduction/component instances. |

The component-finiteness condition is independent of normalization: it is a
property of the topology of quasi-compact opens and can be reused by
birational, divisor, and rational-map arguments without importing a chosen
normalization construction.  The coproduct finite-component leaf turns that
property into the two morphism instances required by normalization.  The
coproduct and normalization leaves are separate so applications that only
need generic-point residue fields do not import relative normalization.

For a scheme locally of finite type over a field, the global prerequisites and
their reduction and irreducible-component variants are canonical instances in
`SchemeOverField.Normalization`. This keeps normalization comparison statements
free of chapter-local instance declarations while leaving ordinary typeclass
inference available to downstream proofs.

## Scheme Normalization

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Normalization/LocallyNoetherian` | Generic-point prerequisites and the integral-normal-locally-Noetherian open-cover predicate. | `Normalization.LocallyNoetherian.instGenericPointsQuasiCompact`, `instGenericPointsQuasiSeparated`, and `Open.Cover.IsIntegralNormalLocallyNoetherian`. |
| `Normalization/Stalk/Basic` | Normalization pushforward stalks, their source maps, and reduced total quotient rings. | `Normalization.Stalk.{pushforward, pushforwardMap, reducedIntegralClosure}` and their canonical algebra instances. |
| `Normalization/Stalk/Quotient` | The local normalization quotient, its length, and its module-category owner. | `Stalk.{pushforwardQuotient, pushforwardQuotientLength, pushforwardQuotientModule}`. |
| `Normalization/Stalk/Nagata` | Nagata-ring structure at a normalization source stalk. | `Stalk.instNagataRing`. |
| `Normalization/Stalk/Completion` | Completion maps, scalar towers, quotient modules, and finite-stage computations. | `Stalk.{completion, completionToNormalization, completionToPushforward}`, the two `eval_*` formulas, and the two source-map comparison formulas. |
| `Normalization/Structure` | The global normalization structure morphism and its cokernel. | `Normalization.Structure.{pushforwardUnit, map, quotient}`. |
| `Normalization/Curve/LocallyNoetherian` | One-dimensional locally Noetherian normalization consequences. | `Normalization.Curve.{isIntegralTo, factorsThroughReduction, fiberFinite, residueFieldFiniteOver, pushforwardStalkEquivReducedIntegralClosure}`. |
| `Normalization/Curve/Nagata/Basic` | Global, local-stalk, and quotient normalization facts for reduced Nagata curves. | `Normalization.Curve.Nagata.{finiteTo, Structure, Local}`. |
| `Normalization/Curve/Nagata/Completion` | Completion comparisons and completed-stalk consequences for reduced Nagata curves. | `Normalization.Curve.Nagata.Completion`, including the selected equivalences and `*_spec` equations. |
| `Normalization/Curve/Nagata` | Convenience import for the reduced-Nagata-curve API. | Import when both local and completion facts are needed. |
| `Normalization/Branch` | Branch-number formulas over the ordinary point fiber of the normalization map. | `Normalization.{branchNumberAt_eq_fiberCard, geometricBranchNumberAt_eq_tsumSepDegree}`. |
| `Normalization` | Convenience import for the whole scheme-normalization family. | Import when several of the preceding layers are needed. |

Dependency direction:

```text
LocallyNoetherian -> Stalk/Basic -> Stalk/Quotient -> Stalk/Completion
Stalk/Nagata ----------------------------------------^
LocallyNoetherian, Stalk/Basic -> Curve/LocallyNoetherian
Structure, Stalk/Nagata, Stalk/Quotient, Curve/LocallyNoetherian -> Curve/Nagata/Basic
Curve/Nagata/Basic, Stalk/Completion -> Curve/Nagata/Completion -> Curve/Nagata
GenericPoints/Coproduct/FiniteComponents -> Normalization/Branch
all leaves -> Normalization
```

The completion maps use the general `AdicCompletion.extensionMap` construction
and retain both finite-stage evaluation equations and source-map equations.
This lets downstream arguments move between completion towers, stalk maps, and
module quotients without recreating an ad hoc `liftAlgHom`.  Chosen comparison
maps in the reduced-Nagata-curve layer expose `*_spec` equations; consumers
therefore use those equations rather than relying on their chosen witnesses.

## Valuative Criteria

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/ValuativeCriterion/DVR` | DVR-restricted valuative squares and global DVR criteria. | `DvrValuativeCommSq` and `ValuativeCriterion.DVR`. |
| `Morphism/ValuativeCriterion/UniversallyClosed` | The existence consequence of universal closedness. | `UniversallyClosed.valuativeCriterion`. |
| `Morphism/ValuativeCriterion/Factorization` | Valuative squares with a specified factorization of the generic arrow. | `ValuativeCommSqFactorsThrough` and `ValuativeCriterion.Along`. |
| `Morphism/ValuativeCriterion/DVR/Factorization` | DVR-restricted factorization criteria. | `DvrValuativeCommSqFactorsThrough` and `ValuativeCriterion.DVR.Along`. |
| `Morphism/ValuativeCriterion/DVR/GenericPoint` | DVR-valuative squares based at a prescribed set of source points. | `DvrValuativeCommSqAt`, `DvrValuativeCriterionAt`, and the generic-point specializations. |
| `Morphism/ValuativeCriterion/NormalCurve` | Punctured normal-integral-curve test configurations. | `NormalCurvePunctureValuativeCommSq` and `NormalCurvePunctureValuativeCriterion`. |
| `Morphism/ValuativeCriterion` | Convenience import for the complete valuative-criterion family. | Default import when several test classes are used. |

The generic affine-range consequence for surjective morphisms is owned separately by
`Morphism/Surjective`: `Surjective.open_eq_top_of_range_subset` is the point-set bridge,
`Surjective.isAffine_of_range_subset_affineOpen` is its positive affine consequence, and
`Surjective.not_range_subset_affineOpen` is the nonaffine-target form. Concrete examples should
specialize these statements instead of rebuilding the range argument.

The point-set parameter is the primary reusable owner: criteria at generic points are abbreviations
obtained by choosing `genericPoints X`, rather than a second parallel
structure.  This lets later valuative arguments choose closed points, generic points, or any other
geometrically meaningful testing set without rebuilding the square data.

The factorization owners deliberately retain the chosen factorization as data: a condition that
only says that it exists would force every downstream lifting argument to choose it again. The
normal-curve configuration is independent from the DVR restriction and therefore remains a
parallel test object, rather than an artificial specialization of it.

## Fibre Dimensions And Degrees

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/FiberDimension` | Local fibre dimensions expressed by the relative dimension of stalk maps. | `fiberDimensionAt` and `fiberDimensionLELocus`. |
| `Morphism/FiberDimension/Operations` | Composition and base-change formulas for local fibre dimension. | `fiberDimensionAt_comp_le`, the two additivity criteria, and the pullback invariance bridges. |
| `Morphism/RelativeDimension` | Fixed and bounded relative dimensions for locally finite-type morphisms. | `RelativeDimensionLEAt`, `RelativeDimensionLE`, and `RelativeDimension`. |
| `Morphism/RelativeDimension/Operations` | Base-change and composition rules for fixed and bounded relative dimensions. | `relativeDimension_baseChange`, `relativeDimensionLE_baseChange`, `relativeDimensionLE_comp`, and `relativeDimension_comp_of_flat`. |
| `Morphism/RelativeDimension/QuasiFinite` | The dimension-zero characterization of pointwise and global quasi-finiteness. | `quasiFiniteAt_iff_fiberDimensionAt_eq_zero` and `locallyQuasiFinite_iff_relativeDimension_zero`. |
| `Morphism/FiberDegree` | Global sections, residue-field algebra, degree, and uniform degree bounds of fibres. | `fiberGlobalSections`, `fiberDegree`, `degreesOfFibresBoundedBy`, and `universallyBoundedFibres`. |

This leaf is intentionally independent of finite local freeness: it defines a numerical fibre
degree for an arbitrary morphism, while `Morphism/FiniteLocallyFree` supplies the common
constant-rank hypotheses used to prove bounds in applications.

## Birational Function-Field Degrees

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Morphism/Birational/FunctionFieldDegree` | The finite degree of an explicitly supplied extension of function fields. | `Scheme.Hom.functionFieldDegree`, `functionFieldDegree_eq_finrank`, and `functionFieldDegree_comp`. |
| `Morphism/Birational/Objects` | Birationality of irreducible schemes and schemes over a base. | `Birational`, `genericPointOver`, and `BirationalOver`. |
| `Morphism/Birational` | Generic-point birationality together with function-field degree infrastructure. | `IsBirational` and the complete function-field-degree API. |
| `Morphism/Modification` | Proper birational morphisms between integral schemes. | `IsModification` and `isModification_iff`. |
| `Morphism/Alteration` | Proper dominant morphisms finite over a nonempty open. | `IsAlteration` and `isAlteration_iff`. |

The function-field degree owner deliberately takes the `Algebra` instance as part of its ambient
data: Mathlib supplies `Scheme.functionField`, while the appropriate map of function fields is
established by the application.  This keeps the numerical definition independent of a particular
construction of a dominant-morphism map and lets generic-fibre and alteration arguments share it.

## Seminormal and Absolutely Weakly Normal Schemes

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Seminormal` | Affine-local seminormality and absolute weak normality of schemes. | `Scheme.Seminormal`, `Scheme.AbsolutelyWeaklyNormal`, and their affine-neighbourhood criteria. |

This leaf specializes `Scheme.HasRingPropertyLocally` to the neutral ring-level owners
`SeminormalRing` and `AbsolutelyWeaklyNormalRing`.  It deliberately does not package a chosen
seminormalization or weak normalization: those are separate construction layers whose data can
depend on an application-specific universal property.

## Fitting Ideal Sheaves

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Module/FittingIdeal` | Fitting ideals of quasi-coherent scheme modules with finite affine sections. | `Scheme.HasFiniteAffineSections`, `Scheme.fittingIdealSheaf`, and `fittingIdealSheaf_ideal`. |

This owner deliberately returns Mathlib's `Scheme.IdealSheafData`, rather than a parallel
ideal-sheaf structure. It is the common input for Fitting loci, closed subschemes, and blowups;
applications should import this leaf directly when only the affine-open computation is needed.
`hasFiniteAffineSections_of_isFiniteType_of_isQuasicoherent` records the expected mathematical
bridge as a theorem, but is intentionally not a global instance: concrete ideal-sheaf data must
not acquire `sorryAx` through unfinished proof infrastructure.

## Closed Subschemes And Reductions

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `IdealSubobject` | The Scheme spelling of the underlying ringed-space ideal subobject, together with kernel ideals and `IdealSheafData` readout. | `Scheme.IdealSubobject`, `Scheme.IdealSubobject.toModule`, `Scheme.Hom.kernelIdealSubobject`, and `IdealSheafData.{toSubobject, toModule, toModuleIso, toModuleIso_hom_arrow, toModuleIso_inv_arrow, toSubobject_arrow_comp_quotient, kernelIdealSubobject_subschemeι, ker_toSubobject}`. All morphisms remain in the ringed-space module presentation that owns the subobject. |
| `Spec/IdealSubobject` | The affine quotient closed immersion, its localized stalk map, and the explicit tilde-ideal presentation of its kernel subobject. | `Spec.{quotientMap, quotientMap_isAssociated, quotientIsoSubscheme, quotientIsoSubscheme_hom_subschemeι, quotientOverIso}`, `Spec.quotientMap.stalkArrowIso`, and `Spec.tildeIdeal.{ι, toRingedSpaceι, subobject, moduleIso, moduleIso_hom_arrow}`. The final identification `(R ⧸ I)_q ≃ R_p ⧸ I R_p` belongs to the ring-level quotient/localization owner and is not reconstructed from a deferred kernel equality. |
| `IdealSubobject/Pullback` | The bridge from Mathlib ideal-sheaf pullback to the image subobject of the pulled-back ideal map. | `IdealSheafData.toSubobject_comap`. |
| `IdealSubobject/Quasicoherent` | The equivalence between local generation and quasicoherence for scheme ideal sheaves, with an explicit bridge between the ringed-space and `Scheme.Modules` presentations. | `Scheme.IdealSubobject.isLocallyGeneratedBySections_iff_isQuasicoherent` and `Scheme.Modules.IdealSubobject.isLocallyGeneratedBySections_iff_isQuasicoherent`. |
| `IdealSheafData/Factorization` | Universal factorization through the closed subscheme cut out by an ideal sheaf. | The explicit `IdealSheafData.lift`, its factorization and uniqueness laws, the ideal-containment criterion, and the reduced-source `exists*_lift_iff_range_subset` bridges; arbitrary closed-immersion range recognition belongs to `Morphism/ClosedImmersion`. |
| `Reduced` | Scheme-level recognition of reducedness through open sections, stalks, local ring properties, and affine opens. | `Scheme.{isReduced_iff, isReduced_iff_stalkwise, isReduced_iff_hasRingPropertyLocally}` and `IsReduced.{iff_exists_affineOpenCover, iff_forall_affineOpen}`. The stalkwise and local-ring readouts carry the same source tags as the chapter recognition statements. |
| `ClosedSubscheme/Closure` | Scheme-theoretic closures of open subschemes and the scheme-theoretic density predicate. | `schemeTheoreticClosure`, `schemeTheoreticClosureIn`, and `schemeTheoreticallyDense`. |
| `ClosedSubscheme/Structure` | Scheme structures on a prescribed closed subset as the fixed-support fiber of mathlib's ideal-sheaf data. | `Scheme.ClosedSubschemeStructure` and its `ideal`, `subscheme`, `ι`, range, and kernel readouts; `ClosedSubschemeStructure.ofIdeal` embeds any existing Mathlib datum into the fiber over its own support. |
| `ClosedSubscheme/Pullback` | Inverse-image structures on inverse images of prescribed closed subsets. | `ClosedSubschemeStructure.{comap, support_comap, comapIso, comapIso_hom_fst, comapIso_inv_ι}` project directly to Mathlib's ideal-sheaf pullback; `IdealSheafData.toSubobject_comap` identifies the generic image ideal, while `Scheme.Hom.kernelIdealSubobject_pullback_snd` is the source-facing closed-immersion form and `ker_pullback_snd` bridges the alternate ideal-sheaf orientation. |
| `ClosedSubscheme/Reduced` | Canonical reduced structures, radical fixed points, and nilradical reductions. | `ClosedSubschemeStructure.{reduced, reduced_top_subscheme, reduced_top_ι, isReduced_iff_eq_reduced, existsUnique_reduced}`, the raw `IdealSheafData` bridges, and `reduction`. The whole-space bridge identifies both the scheme and inclusion with the nilradical reduction without packaging a deferred equality into new isomorphism data. The reduction readouts `isClosedImmersion_reductionι` and `reductionι_isIso` are theorem-level companions; the reduced-scheme inclusion invertibility result is not a global instance while deferred, so no inverse is selected by typeclass search. |
| `Reduction/Functor` and `Reduction/Coreflection` | Functorial reduction and its universal property as the coreflector onto reduced schemes. | `Scheme.{reductionMap, reductionFunctor, reductionιNatTrans}`, `Scheme.Hom.{nilradical_le_ker_of_isReduced, reductionι_ker_le_ker_of_isReduced, reductionLift, reductionHomEquiv}`, and `Scheme.Reduced.{coreflector, homEquiv, adjunction, adjunction_counit_app}`. Concrete maps, equivalences, functors, natural transformations, and the adjunction are named owners; proposition-valued factorization, uniqueness, functoriality, and naturality laws remain separate. The kernel companion is retained for downstream closed-subscheme arguments even though the nilradical statement is the more primitive owner. |
| `ClosedSubscheme/IrreducibleComponent` | The closed subset, reduced induced scheme, and canonical immersion attached to an irreducible component. | `irreducibleComponentClosed`, `irreducibleComponentSubscheme`, `irreducibleComponentSubschemeι`, and `mem_irreducibleComponentClosed`. |
| `ClosedSubscheme/ConnectedComponent` | The canonical flat ideal-sheaf, scheme, and immersion attached to a connected component, with representative-independent specification and uniqueness APIs. | `connectedComponentIdealSheafData`, `connectedComponentIdealSheafData_flat`, `connectedComponentIdealSheafData_support_eq_set`, `connectedComponentSubscheme`, and `connectedComponentSubschemeι`. |
| `ClosedSubscheme/Proper` | Properness over a base of a closed subset through its reduced induced closed subscheme. | The transparent predicate `ClosedSubset.IsProperOver` and the source comparison `isProperOver_tfae`. |
| `ClosedSubscheme` | Convenience import for the closed-subscheme reduction, component, and properness API. | Default import for arguments crossing among support, reduced induced scheme structures, irreducible or connected components, reduction, and properness over a base. |
| `Reduction/Over` and `Reduction/Over/Coreflection` | Relative nilradical reduction in the slice over a fixed base, with its inclusion, functorial, and universal coreflection API. | `AlgebraicGeometry.Over.{reduction, reductionι, reductionMap, reductionMap_w, reductionMap_left, reductionMap_id, reductionMap_comp, reductionFunctor, reductionFunctor_obj, reductionFunctor_map, reductionιNatTrans, reductionι_naturality}` and `Over.Hom.{reductionLift, reductionLift_w, reductionLift_reductionι, eq_reductionLift, reductionLift_comp_reductionι, reductionHomEquiv}`, together with `Over.Reduced.{coreflector, homEquiv, adjunction, adjunction_counit_app}`; `reduction` and `reductionι` are transparent specializations, so reducedness and monomorphism are inferred from the absolute and `Over.homMk` instances. The reduced-source `reductionι_isIso` is an explicit theorem rather than an unfinished global `IsIso` instance. |

Dependency direction:

```text
Mathlib IdealSheaf/Subscheme -> ClosedSubscheme/Structure -> ClosedSubscheme/Reduced
Mathlib Topology/Irreducible -> ClosedSubscheme/IrreducibleComponent
Mathlib Topology/Connected/Clopen -> ClosedSubscheme/ConnectedComponent
ClosedSubscheme/Reduced -> ClosedSubscheme/Proper, ClosedSubscheme/IrreducibleComponent
ClosedSubscheme/Structure -> ClosedSubscheme/Pullback
ClosedSubscheme/Closure, ClosedSubscheme/Proper, ClosedSubscheme/Pullback,
  ClosedSubscheme/IrreducibleComponent,
  ClosedSubscheme/ConnectedComponent -> ClosedSubscheme
```

Mathlib remains the sole owner of concrete ideal-sheaf, closed-subscheme, and nilradical data.
`ClosedSubschemeStructure Z` only names the fiber of `IdealSheafData.support` over `Z`; its scheme
and immersion are projections of the underlying ideal data rather than stored duplicates.
`ClosedSubschemeStructure.ofIdeal` is the canonical entry from raw Mathlib data and stores no
additional witness. The reduced owner uses Mathlib's `vanishingIdeal` directly, and this layer
imports no Chapter module.

## Affine Base Change, Field Extensions, And Geometric Local Properties

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `BaseChange/Basic` | Pullback of indexed open families and modules along an arbitrary scheme base change. | `baseChangeOpenFamily` and its cover/affineness criteria for an arbitrary index type, plus `Scheme.Modules.baseChangeModule`. |
| `BaseChange/Affine` | Pullback along an arbitrary commutative-algebra map `A → B`. | `Scheme.AffineBaseChange.specMap`, `baseChange`, `toSource`, `toBase`, the tower owners `specMap_comp`, `iteratedIso`, and `iteratedIso_hom_map`, and the `map`/`mapAlg` comparison owners; modules use `Scheme.Modules.AffineBaseChange.baseChange`. |
| `BaseChange/Subalgebra` | The canonical affine base-change map from `A → B` to a subalgebra `A' ⊆ B`, with projection computations. | `Scheme.AffineBaseChange.Subalgebra.map`, `map_toSource`, and `map_toBase`. |
| `FieldExtension/Basic` | The field-extension specialization of affine base change. | `FieldExtension.specMap`, `baseChange`, `toSource`, `toBase`, and `Scheme.Modules.FieldExtension.baseChange`. |
| `FieldExtension/Branch` | Pointwise geometric branch-number invariance under a field extension. | `FieldExtension.Over.geometricBranchNumberAt_eq`. |
| `FieldExtension/Unibranch` | Pointwise geometric-unibranchness invariance under a field extension. | `FieldExtension.Over.Unibranch.isGeometricallyUnibranchAt_iff`. |
| `FieldExtension` | Convenience import for the basic field-extension, pointwise branch/unibranch, and Galois-independent component-comparison leaves. | The `Basic`, `Branch`, `Unibranch`, `Comparison`, `ConnectedComponents`, and `ConnectedComponents/Finite` leaves. |
| `FieldExtension/GeometricallyIrreducible` | The named separably closed base-field theorem for the spectrum of a field extension. | The theorem in the `FieldExtension` namespace. |
| `FieldExtension/IrreducibleComponents` | Preimage decomposition, image map, and source-projection equivalence on irreducible components after field extension. | `FieldExtension.Irreducible.componentsMap`, its canonical `fiber`, `preimage_component_eq_iUnion_fiber`, surjectivity, the explicit geometric-irreducibility bridge `componentsEquiv_of_geometricallyIrreducible`, and its separably-closed specialization. |
| `FieldExtension/Equivariance` | Lifting an endomorphism of `Spec K` over `Spec k` to the field-extension base change. | `FieldExtension.Equivariance.map`, with `map_id`, `map_comp`, and projection formulas. |
| `FieldExtension/Comparison` | Galois-independent comparison maps between field-extension base changes induced by a `k`-algebra embedding, with projection and contravariant computation APIs. | `FieldExtension.Comparison.{baseMap, hom, connectedComponentsMap}` together with their `*_id`, `*_comp`, and projection formulas. |
| `FieldExtension/ConnectedComponents` | Image of connected components under the canonical source projection after field extension. | `FieldExtension.Connected.image_component_eq`. |
| `FieldExtension/ConnectedComponents/Finite` | Finiteness and finite-type openness consequences for connected components after a field extension. | `FieldExtension.Connected.finite_components_of_compact_open` and `isOpen_component_of_finiteType`. |
| `FieldExtension/Galois/Basic` | Galois-induced automorphisms of `Spec K` and of a field-extension base change. | `FieldExtension.Galois.baseAut`, `map`, `aut`, and `opAutHom`, with projection and group-law APIs. |
| `FieldExtension/Galois/ConnectedComponents` | Canonical direct and opposite Galois actions on connected components after field extension. | `FieldExtension.Galois.Connected.instMulAction`, `instOppositeMulAction`, and computation lemmas. |
| `FieldExtension/Galois/ConnectedComponents/Descent` | Fixed-component criterion over a separable closure, expressed by equality of representative-independent component subsets. | `FieldExtension.Galois.Connected.Descent.fixed_iff_exists` and `fixed_iff_exists_map`. |
| `FieldExtension/Galois/ConnectedComponents/Continuity` | Continuity of the Galois action on connected components under compactness and open-component hypotheses. | `FieldExtension.Galois.Connected.Continuity.continuousSMul_of_compact_open`. |
| `FieldExtension/Galois/Closeds` | Direct and opposite Galois actions on bundled closed subsets after field extension, with explicit preimage and fixed-point APIs. | `FieldExtension.Galois.Closeds.preimage`, `galoisPreimage`, `invariant`, and membership bridges. |
| `FieldExtension/Galois/Closeds/Descent` | Descent of Galois-fixed closed subsets to the source, including range and existential preimage formulations. | `FieldExtension.Galois.Closeds.Descent.exists_preimage_eq`, `invariant_eq_range`, and membership criterion. |
| `FieldExtension/Galois/IrreducibleComponents` | Canonical direct and opposite Galois actions on irreducible components after field extension, with the orbit/fiber characterization. | `FieldExtension.Galois.Irreducible.equiv`, action instances, and `componentsMap_eq_iff_exists_op`. |
| `FieldExtension/Galois/IrreducibleComponents/Descent` | Finite orbit decomposition of the preimage of an irreducible component over an algebraic closure. | `FieldExtension.Galois.Irreducible.Descent.preimage_eq_iUnion_orbit`. |
| `FieldExtension/Galois/Comparison` | Comparison morphisms between base changes along a chosen embedding of separable closures, including source/base projection formulas, restriction homomorphisms, and component naturality.  The neutral affine-base-change leaf owns the tower isomorphisms. | `FieldExtension.Galois.SepClosure.restrict`, `baseAut`, `pullback`, `map_bijective`, `componentsEquiv`, and their compatibility theorems; use `Scheme.AffineBaseChange.iteratedIso` for a tower of affine base changes. |
| `FieldExtension/Galois/CompactOpen` | Finite-intermediate-field descent and open-subgroup stabilizers for compact opens after a Galois field extension. | `FieldExtension.Galois.CompactOpen.exists_finiteSubextension_preimage_eq` and `exists_openSubgroup_stabilizing`. |
| `FieldExtension/Galois` | Convenience import for Galois field-extension infrastructure. | The `Basic`, connected-component action/descent/continuity, closed-subset action/descent, irreducible-component action/descent, `Comparison`, and `CompactOpen` leaves. |
| `FieldExtension/Over` | The field-extension pullback presented in `Over (Spec K)`. | `FieldExtension.Over.baseChange` and `toSource`. |
| `FieldExtension/Normalization/BaseChange` | The normalization of an algebraic field-extension base change, presented over the extension field. | `FieldExtension.Normalization.baseChange` and its locally-finite-type, finite-component, and generic-point prerequisite theorems. |
| `FieldExtension/Normalization/Comparison` | The canonical comparison from normalization after field extension to field extension after normalization. | `FieldExtension.Normalization.{lift, lift_unique, pullbackComparison, comparison}`, its two projection computations, and the separable/isomorphism and universal-homeomorphism theorems. |
| `FieldExtension/Normalization` | Convenience import for the normalized field-extension base change and comparison API. | Default import when an application needs both layers. |
| `FieldExtension/Reduced` | The reduction of a field-extension base change, presented over the extension field. | `FieldExtension.Reduced.baseChange`. |
| `FieldExtension/Stalk/Basic` | Pointwise tensor, residue-field, and source-stalk data for a field-extension base change. | `FieldExtension.Stalk.pointTensor`, `stalkTensor`, `pointPrime`, and their canonical algebra owners. |
| `FieldExtension/Stalk/Completion` | Completed-stalk and formal-power-series presentation transport after field extension. | `FieldExtension.Stalk.Completion.Source.completedStalk`, `BaseChange.completedStalk`, `Presentation.ideal`, `Presentation.quotient`, and `exists_algEquiv_of_dim_eq_of_isSeparable`. |
| `FieldExtension/Stalk/ClosedFiber` | Closed fibres of base-change stalks and their compatible scalar structures. | `FieldExtension.Stalk.ClosedFiber.quotient`, `quotientAlgEquiv` to `Ideal.Fiber`, `pointTensorMap` with leg formulas, and named algebra owners. |
| `FieldExtension/Stalk/Local` | Local, faithfully-flat, and localization facts for the pointwise API. | `FieldExtension.Stalk.Local.toSourceMap_isLocal`, `toSourceMap_faithfullyFlat`, and the localization statements. |
| `FieldExtension/Stalk` | Convenience import for the complete field-extension stalk API. | The `Basic`, `ClosedFiber`, and `Local` layers. |

Dependency direction:

```text
BaseChange/Basic -> BaseChange/Affine -> BaseChange/Subalgebra -> FieldExtension/Basic
                                      -> FieldExtension/Comparison -> FieldExtension
                                      -> FieldExtension/ConnectedComponents -> FieldExtension
                                      -> FieldExtension/ConnectedComponents/Finite -> FieldExtension
                                      -> FieldExtension/GeometricallyIrreducible -> FieldExtension/IrreducibleComponents
                                      -> FieldExtension/Equivariance
                                      -> FieldExtension/Galois/Basic
                                         ├─> FieldExtension/Galois/ConnectedComponents
                                         │   └─> FieldExtension/Galois/ConnectedComponents/Descent
                                         │   └─> FieldExtension/Galois/ConnectedComponents/Continuity
                                         ├─> FieldExtension/Galois/Closeds
                                         │   └─> FieldExtension/Galois/Closeds/Descent
                                         ├─> FieldExtension/Galois/IrreducibleComponents
                                         ├─> FieldExtension/Galois/Comparison
                                         └─> FieldExtension/Galois/CompactOpen
FieldExtension/Galois/Basic, FieldExtension/Galois/ConnectedComponents,
  FieldExtension/Galois/ConnectedComponents/Descent,
  FieldExtension/Galois/ConnectedComponents/Continuity,
  FieldExtension/Galois/Closeds, FieldExtension/Galois/Closeds/Descent,
FieldExtension/Galois/IrreducibleComponents, FieldExtension/Galois/Comparison,
FieldExtension/Galois/CompactOpen -> FieldExtension/Galois
                                      -> FieldExtension/Over -> FieldExtension/Reduced
                                                              -> FieldExtension/Branch
                                                              -> FieldExtension/Unibranch
                                      -> FieldExtension/Normalization/BaseChange
                                      -> FieldExtension/Stalk/Basic
FieldExtension/Normalization/BaseChange -> FieldExtension/Normalization/Comparison
                                         -> FieldExtension/Normalization
FieldExtension/Over -> FieldExtension/Normalization/BaseChange
                                                  -> FieldExtension/Stalk/Completion
                                                  -> FieldExtension/Stalk/ClosedFiber
                                                     -> FieldExtension/Stalk/Local
                                                        -> FieldExtension/Stalk
```

Applications over a general ring map should import `BaseChange/Affine`; field-specific arguments
should use `FieldExtension` for its concise specialization names.  The module pullback lives with
the base-change geometry so that triviality and descent statements do not reconstruct the same
pullback term locally.

### Geometric Local Properties

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Geometrically/Connected` | Geometric connectedness of a scheme morphism to the spectrum of a field. | `AlgebraicGeometry.GeometricallyConnected` and its canonical/base-change iff theorems. |
| `Geometrically/Connected/Descent` | Galois field-extension descent of connectedness and the connected-source/connected-target geometric-connectedness transfer. | `connectedSpace_fieldExtensionBaseChange_target_of_connectedSpace_source_of_connectedSpace_target`, `not_connectedSpace_of_connectedSpace_fieldExtensionBaseChange_source_of_not_connectedSpace_fieldExtensionBaseChange_target`, and `geometricallyConnected_of_connectedSpace_target_of_geometricallyConnected_source`. |
| `Geometrically/Connected/ResidueField` | Residue-field algebraic-closure and rational-point criteria for geometric connectedness. | `geometricallyConnected_of_connectedSpace_of_residueFieldMap_algebraicClosure_eq_bot`, `geometricallyConnected_of_connectedSpace_of_residueFieldAlgebraOverField_algebraicClosure_eq_bot`, and `geometricallyConnected_of_connectedSpace_of_isIso_residueFieldMap`. |
| `Geometrically/ConnectedComponent` | Geometric connectedness of canonical connected-component subschemes under componentwise geometric irreducibility. | `GeometricallyConnected.Components.isConnected` and `GeometricallyConnected.Components.of_geometricallyIrreducible`. |
| `Geometrically/Integral` | The affine bridge from geometric integrality to scheme-level geometric irreducibility and ring-level geometric reducedness. | `SchemeOverField.geometricallyIntegral_spec_iff_geometricallyIrreducible_and_isGeometricallyReduced`. |
| `Geometrically/Irreducible` | Affine tensor-product base-change stability for geometric irreducibility. | `SchemeOverField.geometricallyIrreducible_tensorProduct_projection` and its canonical instance. |
| `Geometrically/IrreducibleComponent` | Componentwise geometric irreducibility using canonical reduced induced closed subschemes, and the finite connected-component consequence. | `GeometricallyIrreducible.Components.all`, `all_iff`, and `finiteConnectedComponents`. |
| `Geometrically/IrreducibleCriteria` | Self-product and field-extension invariance plus separable-closed, finite-separable, and separable-closure tests for geometric irreducibility. | `geometricallyIrreducible_iff_irreducibleSpace_selfFiberProduct`, `geometricallyIrreducible_iff_fieldExtensionBaseChangeToBase`, `geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed`, `irreducibleSpace_fieldExtensionBaseChange_of_irreducibleSpace_of_isSepClosed`, and the finite-separable/separable-closure criterion family. |
| `Geometrically/IrreducibleDenseResidueField` | The dense residue-field-map-isomorphism criterion for geometric irreducibility. | `geometricallyIrreducible_of_irreducibleSpace_of_dense_isIso_residueFieldMap`. |
| `Geometrically/FiniteSeparableComponents` | Finite-separable field extensions making all irreducible components geometrically irreducible. | `exists_finiteSeparable_fieldExtension_irreducibleComponentsGeometricallyIrreducible`. |
| `Geometrically/IrreducibleGenericPoint` | Generic-point residue-field criteria for geometric irreducibility. | `geometricallyIrreducible_iff_geometricallyIrreducible_residueField_genericPoint` and `geometricallyIrreducible_residueField_genericPoint_iff_separableClosure_eq_bot`. |
| `Geometrically/IrreducibleLocal` | Section-ring and open-cover criteria for geometric irreducibility, including nonempty open-subscheme stability. | `GeometricallyIrreducible.sections`, `IsOpenCover`, the affine/open-cover iff family, and `of_nonempty_open`. |
| `Geometrically/IrreducibleComponents` | Irreducible-component equivalences induced by a geometrically irreducible pullback projection. | `GeometricallyIrreducible.pullbackSndComponentsEquiv`, `pullbackFstComponentsEquiv`, their explicit-proof `_of` variants, and their canonical-def theorems. |
| `Geometrically/PointwiseIntegral` | Stalkwise geometric pointwise integrality over a field. | `IsGeometricallyPointwiseIntegralAt`, `IsGeometricallyPointwiseIntegral`, and `geometricallyIntegral_iff_forall_isIntegral_pullback`. |
| `Geometrically/PointwiseRegular` | Stalkwise geometric regularity over a field for locally Noetherian schemes. | `IsGeometricallyRegularAt`, `IsGeometricallyRegular`, and `isGeometricallyRegularAt_iff`. |
| `Geometrically/Normal` | Stalkwise and affine-open geometric normality over a field. | `SchemeOverField.geometricallyNormalAt`, `geometricallyNormal`, `affineOpenSectionsGeometricallyNormal`, and their iff APIs. |
| `Geometrically/Reduced` | Pointwise geometric reducedness and its perfect-field comparison. | `geometricallyReducedAt`, `geometricallyReduced_iff_morphismGeometricallyReduced`, and the perfect-field bridge. |
| `Geometrically` | Convenience import for the connected, irreducibility, integral, regular, and reduced field-extension APIs. | Default import when several geometric properties occur. |

Dependency direction:

```text
Geometrically/Connected/Descent -> Geometrically/Connected/ResidueField
Geometrically/Connected, Geometrically/Connected/Descent,
Geometrically/Connected/ResidueField, and the remaining geometric leaves -> Geometrically
```

The field-extension construction is separated from the geometric predicates because it is also
used by residue-field, fiber, and dimension arguments. The connected, irreducible, integral, regular, and
reduced leaves do not force a synthetic common predicate: their field-extension quantifiers and local
conditions are genuinely different, so their direct mathlib-style owners remain the more usable
public surface.

## Divisors And Local Rings

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Divisor/LocallyPrincipal` | Locally principal closed subschemes through local ideal-sheaf generators. | `IsLocallyPrincipalClosedSubscheme` and its local-generator criterion. |
| `Divisor/EffectiveCartier` | Effective Cartier divisors as closed immersions with invertible ideal sheaf. | `AlgebraicGeometry.IsEffectiveCartierDivisor` and `isEffectiveCartierDivisor_iff`. |
| `Divisor/EffectiveCartier/IdealSheaf` | Kernel-ideal-sheaf presentation and associated-sheaf `Fact` bridge for an effective Cartier closed immersion. | `Scheme.IdealSheafData.{isEffectiveCartierDivisor_iff_hasInvertibleIdealSheaf, effectiveCartierIdealFact}`. |
| `Divisor` | Convenience import for both Cartier layers. | Default import for divisor arguments that cross the local-principal/effective-Cartier boundary. |
| `Branch` | Branch counts from chosen henselizations of a scheme stalk. | `Scheme.{branchNumberAt, geometricBranchNumberAt}` and their definition lemmas. |
| `Unibranch` | Pointwise and global unibranch and geometrically-unibranch predicates. | `Scheme.{isUnibranchAt, isGeometricallyUnibranchAt, IsUnibranch, IsGeometricallyUnibranch}`. |
| `LocalRing/Completion` | Reduction of completed stalks to ordinary residue fields. | `quotientMaximalIdealResidueFieldRingEquiv` and `completedStalkResidueFieldMap`. |
| `LocalRing` | Convenience import for scheme-local-ring constructions. | Default import for completed-stalk, branch-count, or unibranch arguments. |
| `GlobalSections` | The intrinsic global-functions ring, explicit affine-base maps, their bundled algebra owner, open-section maps/algebras, and induced affine morphisms. | `Scheme.globalSectionsRing`, `Scheme.Hom.{globalSectionsMap, globalSectionsAlg, globalSectionsAlgMap, globalSectionsAlgebra, globalSectionsSpecMap}`, `sectionsMapAlong`, `sectionsMap`, `sectionsMap_top`, `sectionsAlgebra`, and `sectionsAlgebraOverSpec`. The intrinsic carrier is `Scheme.globalSectionsRing X`; `globalSectionsAlg f` retains the chosen affine-base morphism. No global `Algebra` instance is registered because the carrier does not determine `f`. |
| `GlobalSections/Representability` | The global-functions presheaf and its integral-affine-line representing object, including the universal coordinate. | `Scheme.GlobalSections.{functor, affineLine, homEquiv, representingIso, universalSection}` and the representability instance. The affine line uses the project-wide finite-dimensional index convention `ULift (Fin 1)`. |
| `GlobalSections/IntegralClosure` | Integral closures of a base field in global functions, first in the explicit bundled algebra and then as its underlying subring. | `Scheme.Hom.{baseFieldIntegralClosureAlg, baseFieldIntegralClosure}`, the connected-reduced field theorem, and the comparison theorem. |
| `OverField/Local` | Stalk and residue-field algebra induced by a structure map to `Spec k`; reexports the residue-field layer. | `Scheme.Hom.{stalkAlgebraOverField, stalkAlgOverField}`, `Scheme.Hom.ResidueField.algebraOfSpec`, and `SchemeOverField.{stalkAlgebra, residueFieldAlgebra}`. |
| `OverField/FunctionField` | Explicit function-field scalar data induced by a chosen structure morphism to `Spec k`. | `SchemeOverField.functionFieldAlgebraMap`, `functionFieldAlgebra`, and `functionFieldCommAlg`. |
| `OverField/BaseField` | Intrinsic predicates identifying a base field through global functions, a function field, or closed-point residue fields, together with an explicit common-overfield specification. | `SchemeOverField.BaseField.{GlobalSections.isIntegrallyClosed, FunctionField.isAlgebraicallyClosed, ClosedPointResidues.CommonOverfield, ClosedPointResidues.CommonOverfield.intersectionSpec, ClosedPointResidues.CommonOverfield.intersectionSpec_iff, ClosedPointResidues.intersection_eq_base}`. The common overfield is bundled so its field and scalar structures are carried by the datum rather than reconstructed by local instances. |
| `OverField/GlobalUnits/Basic` | Finite-generation criteria for global units modulo scalar units under basic geometric hypotheses. | `SchemeOverField.GlobalUnits.moduleFinite_of_normalOpen`, `instModuleFiniteOfIntegralLocallyAlgebraic`, and `instModuleFiniteOfConnectedReduced`. |
| `OverField/GlobalUnits/BaseField` | Base-field criteria for finite global-unit quotients. | `SchemeOverField.GlobalUnits.moduleFinite_of_baseFieldCondition` and the four variety criteria. |
| `OverField/GlobalUnits` | Convenience import for global-unit finite-generation criteria over a field. | Default import for this family of results. |
| `OverField/Sections` | Field specialization and `Over (Spec k)` entry points for global and open sections. | `Scheme.Hom.globalSectionsModuleOverField`, `SchemeOverField.{globalSectionsFunctor, globalSectionsMod, sectionsAlg, sectionsMod, sectionsAlgebra, sectionsModule, globalSectionsModule}`, and the scalar-tower bridge. |
| `GlobalSections/Units` | Quotients of global units by scalar units induced by a structure morphism. | `Scheme.Hom.unitsQuotient` and `unitsQuotient_def`. |
| `OverField/Normalization` | Pointwise normalization invariants of locally algebraic schemes over a field. | `SchemeOverField.deltaInvariantAt` and the stalk Nagata-ring instance. |
| `OverField/CompleteLocalRing` | Finite-variable power-series presentations of completed local rings over a field. | The two `exists_residueField_mvPowerSeries_quotient_*` theorems. |
| `OverField/All` | Convenience import for the complete over-a-field scalar, local-algebra, and global-unit API. | Default import when these field-relative structures are used together. |

The Cartier API keeps the closed immersion as the owner because its ideal sheaf is canonical from
that map. Completed-local-ring reduction is meaningful without a base field, while coefficient
field and formal-power-series statements belong in `OverField`; this prevents field-specific
assumptions from leaking into the basic completion map.

## Varieties Over Fields

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `OverField` | The common slice-category spelling for schemes and commutative algebras over a field. | `SchemeOverField` and `CommAlgOverField`. |
| `Algebraic` | Finite-type and locally-finite-type schemes over a field. | `Algebraic`, `LocallyAlgebraic`, the explicit `Algebraic.ofFiniteType` bridge, and their canonical morphism-property bridges. |
| `Variety` | Integral, separated, finite-type schemes over a field. | `Variety`, its three canonical instances, and `variety_iff`. |
| `Variety/Properties` | Affine, projective, quasi-projective, proper, and smooth variants. | The five `*Variety` typeclasses and their canonical property instances. |
| `Variety/AffinePresentation` | Explicit affine-space presentations and projective-presentation bridges. | `AffineSpacePresentation`, `HasAffineSpacePresentation`, and the three presentation iff theorems. |
| `Variety/Curve` | Dimension-one varieties. | `Curve`, its variety projection, and the dimension-one specification API. |
| `Variety/All` | Convenience import for the complete variety-over-a-field API. | Default import for applications combining modifiers and presentations. |

These typeclasses are placed at the scheme layer because they package a scheme together with a
chosen structure morphism `X ⟶ Spec k`; applications should use `Over (Spec (CommRingCat.of k))`
rather than introducing a parallel carrier-and-map record. `Algebraic` and `LocallyAlgebraic`
remain thin source-facing classes over Mathlib's morphism predicates, while `Variety` adds the
integrality and separatedness conditions intrinsic to that stronger standard notion. The
modifier and presentation leaves depend on the base `Variety` leaf but remain separate so affine
and proper arguments do not need to import projective-space construction data.

## Directed Scheme Limits

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Limit/BaseChange` | Base-change diagrams over a chosen stage and cones induced from arbitrary scheme cones. | `Scheme.baseChangeOverDiagram` and `Scheme.baseChangeOverCone`. |
| `Limit/DirectedAffine` | The explicit `Spec (colimit Γ)` candidate, comparison cone, and limit existence bridge for directed affine scheme diagrams. | `Scheme.Limit.DirectedAffine.{nonemptyCone,scheme,cone,cone_π_app,cone_π_naturality,cone_isLimit,isAffine}`. |
| `Limit/Preservation` | Set-valued presheaves on a scheme slice that preserve directed affine inverse limits. | `Scheme.Over.{PreservesDirectedAffineLimits,preservesDirectedAffineLimits_iff,preservesDirectedAffineLimits_iff_affine_stages}`. |
| `Limit/Preservation/Yoneda` | The functor-of-points characterization of local finite presentation. | `Scheme.Over.Yoneda.{locallyFinitePresentation_iff,preserves_of_locallyFinitePresentation}`. |
| `Limit/LocallyOfFinitePresentation` | The qcqs locally-finite-presentation slice and its object, morphism, and equality descent. | `Scheme.Over.Qcqs.{locallyFinitePresentationProperty,LocallyFinitePresentation}`, `Qcqs.LocallyFinitePresentation.{inclusion,property_iff,baseChange_mem}`, and `Qcqs.Descent.{stage,homStage,eqStage}`. |
| `Limit/FinitePresentation` | Descent of finitely presented schemes, morphisms, and equalities along directed affine limits. | `exists_finitePresentation_stage_of_finitePresentation_limit`, `exists_ge_morphism_stageBaseChange_of_limitBaseChange`, and `exists_ge_eq_stageBaseChange_of_eq_limitBaseChange`. |
| `Limit` | Convenience import for all directed-limit leaves. | Default import when a development combines preservation and descent arguments. |

`Limit/BaseChange` has no directedness or affineness hypotheses, so it can be used for any diagram;
the remaining leaves deliberately retain the limit cone and directedness assumptions as ordinary arguments:
they are part of the mathematical setup already carried by a given inverse-limit construction,
and putting them into a new noncanonical context structure would make local applications harder
to elaborate. `Limit/Preservation` is independent of any site or extension construction, so
extension APIs import it rather than owning a duplicate predicate. Import the narrow leaf when
one variant suffices; use `Limit` when several directed-limit APIs are needed.

The namespaces displayed above are the public owners for this API family. No
historical flat compatibility aliases are exported: downstream code should use
the listed qualified declarations directly.

## Scheme Sites And Finite Affine Families

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `ZariskiSite/Basic` | The big and small Zariski site presentations and their canonical forgetful/source functors. | `bigZariskiSite`, `smallZariskiSite`, and `smallZariskiToScheme`. |
| `Sites/Zariski/Big` | Big Zariski slice functors and their sheaf-level inverse image, both direct-image presentations, bundled topos projections, objectwise comparison/naturality, and lower-shriek exactness. | `Zariski.Big.{map,pullback,inverseImage,morphismOfTopoi}` and its objectwise comparison API; finite-connected instances synthesize from the neutral `Over` and `Functor.SheafPullback` owners rather than local wrappers. |
| `Sites/Zariski` | Convenience import for the canonical Zariski site presentations, big-slice sheaf API, and small/big relation API. | Default import for arguments crossing the small-site and big-site layers. |
| `ZariskiSite/Affine/Basic/Big` | The big affine carrier, its inclusion/source functors, and its ambient restricted comparison topology. | `bigAffineZariskiSite`, `bigAffineZariskiToScheme`, and `bigAffineZariskiRestrictedPrecoverage`. |
| `ZariskiSite/Affine/Basic/Small` | The small affine-open carrier with arbitrary inclusions and its ambient restricted comparison topology. | `smallAffineZariskiSite`, `smallAffineZariskiToOpens`, and `smallAffineZariskiRestrictedPrecoverage`. |
| `ZariskiSite/Affine/Basic` | Convenience import for both affine Zariski carriers and their computation APIs. | Default import for carrier, inclusion, pullback, or comparison-topology arguments. |
| `StandardZariskiCover` | Arbitrary finite-index covers by global distinguished opens, rooted in the canonical ring-level standard-open-cover owner. | `StandardZariskiCover`, `index`, `opens`, `toOpenCover`, and the distinguished-open computations. |
| `StandardZariskiCover/AffineFamily` | Arbitrary finite-index affine-family and affine-slice realizations of a standard Zariski cover, without reindexing through `Fin n`. | `StandardZariskiCover.toAffineFamily`, `affineOverObj`, and `affineOverPresieve`. |
| `StandardZariskiCover/AffineOpen` | Finite standard distinguished-open covers inside one affine open, again presented by the canonical ring-level owner. | `StandardZariskiCover.OnAffineOpen` and its open/inclusion computations. |
| `ZariskiSite/Affine/Cover/Basic` | Convenience import for neutral standard-cover data and affine Zariski carriers. | Narrow import for constructing either affine Zariski cover presentation. |
| `ZariskiSite/Affine/Cover/Big` | Finite standard distinguished-open cover pretopology on the big affine carrier. | `bigAffineZariskiPretopology`, `bigAffineZariskiTopology`, and its ambient-comparison theorem. |
| `ZariskiSite/Affine/Cover/Small` | Finite standard distinguished-open cover pretopology on the small affine carrier. | `smallAffineZariskiPretopology`, `smallAffineZariskiTopology`, and its ambient-comparison theorem. |
| `ZariskiSite/Affine/Cover` | Convenience import for both standard-cover pretopologies. | Default import when an application uses cover presentations on either affine Zariski site. |
| `ZariskiSite/Affine` | Convenience import for the complete affine Zariski site API. | Default import for applications combining affine carriers with finite standard-cover presentations. |
| `ZariskiSite/Pullback` | Generic morphism-property base change on small Zariski sites. | `smallZariskiPullback`. |
| `Sites/Zariski/Small` | Small-to-big Zariski relocalization, its continuity/cocontinuity and Kan-extension interfaces, sheaf inverse image/lower shriek, bundled topos morphism, objectwise computation, and exactness. | `Zariski.SmallToBig.{hasFiniteConnectedLimits,Relocalization.preservesFiniteConnectedLimits}`, together with `relocalizationFunctor`, `inverseImage`, `morphismOfTopoi`, and `lowerShriekAdjunction`; neutral sheaf-pullback infrastructure supplies lower-shriek preservation. |
| `Sites/Zariski/SmallToBig` | Cross-layer small/big Zariski morphisms of topoi and their factorization square. | `Zariski.SmallToBig.smallMorphism`, `morphism_eq_comp_big`, `smallMorphism_comp_site`, and `smallMorphism_eq_comp_big`. |
| `Sites` | Broad entry point for reusable site constructions on schemes. | The topology-independent affine/presentation owners and the Zariski, etale, fppf, smooth, syntomic, and proper-hypercovering families. |
| `Sites/AffineOver` | Affine objects in a scheme slice, their inclusion, pullback closure, and restricted precoverage/topology. | `AffineOver`, `AffineOver.forget`, `AffineOver.Closure.{isomorphisms,pullbacks}`, `AffineOver.{isClosedUnderIsomorphisms,isClosedUnderPullbacks,hasPullbacks}`, `AffineOver.ToScheme.preservesPullbacks`, `affineOverPrecoverage`, and `affineOverTopology`. |
| `Sites/AffineOver/Pretopology` | The pretopology generated by restricting any slice Grothendieck topology to affine objects. | `affineOverPretopology` and its precoverage/topology computations. |
| `Sites/Fppf/Big` | Big fppf slice functors and their sheaf-level inverse image, direct image, and lower shriek. | `Fppf.Big.{inverseImage,directImage,directImage_objObjIso,lowerShriekAdjunction}`; neutral `Over.Map` and `Functor.SheafPullback` instances supply finite-connected preservation. |
| `Sites/Fppf` | The fppf specialization of the affine-slice precoverage, topology, pretopology, and big-slice sheaf functors. | `bigAffineFppfPrecoverage`, `bigAffineFppfTopology`, `bigAffineFppfPretopology`, and the `Fppf.Big` API. |
| `Sites/Ph/Basic` | The proper-surjective topology on `Over S`, the big `ph` topology, and its canonical affine restriction. | `properSurjectiveTopology`, `bigPhSite`, `bigAffinePhPrecoverage`, and `bigAffinePhTopology`. |
| `Sites/Ph/Sheaf` | Singleton-cover equalizers and proper-surjective sheaf criteria for the big `ph` site. | `Scheme.Ph.equalizer`, `Scheme.Ph.equalizerMap`, layered `Scheme.Ph.Sheaf.{IsProperSurjective,IsAffineProperSurjective}` and `Scheme.Ph.Equalizer.{IsProperSurjective,IsAffineProperSurjective}`, plus their Zariski/singleton criteria. |
| `Sites/Ph` | Convenience import for the basic big `ph` site and its singleton-cover sheaf criteria. | Default import for arguments using both the topology and the sheaf API. |
| `Sites/Smooth/Basic` | The canonical big smooth precoverage and Grothendieck topology on schemes. | `bigSmoothPrecoverage`, `bigSmoothSite`, and `bigSmoothSite_eq_toGrothendieck`. |
| `Sites/Smooth/Affine` | The canonical smooth topology on `Over S` and its affine restriction. | `smoothOverTopology`, `bigAffineSmoothPrecoverage`, and `bigAffineSmoothTopology`. |
| `Sites/Smooth/Big` | Big smooth slice functors and their sheaf-level inverse image, direct image, bundled topos projections, objectwise/naturality comparisons, and lower shriek. | `Smooth.Big.{inverseImage,morphismOfTopoi,lowerShriekAdjunction_via_morphism}` and its objectwise comparison API; finite-connected preservation comes from the neutral slice/sheaf-pullback owners. |
| `Sites/Smooth/StandardAffine` | The separate affine-slice pretopology generated by finite standard smooth charts. | `Smooth.StandardAffine.{covering,presieve,pretopology,topology}`, their computation/closure API, and the comparison with the canonical precoverage. |
| `Sites/Smooth/All` | Convenience import for both smooth affine-site layers and the big-slice sheaf API. | Default import when an application needs the canonical restriction, standard-chart presentation, and big smooth functors. |
| `Sites/Syntomic/Basic` | Big syntomic slice functors, continuity/cocontinuity, the map-pullback adjunction, and Kan-extension instances. | `Syntomic.Basic.map`, `Syntomic.Basic.pullback`, `Syntomic.Basic.mapPullbackAdjunction`, and the reusable continuity/Kan-extension instances. |
| `Sites/Syntomic/Big` | Big syntomic sheaf inverse image, direct image, bundled morphisms of topoi, objectwise computations and naturality, direct-image presentation comparisons, and lower-shriek exactness. | `Syntomic.Big.{inverseImage,directImage,morphismOfTopoi,lowerShriekAdjunction_via_morphism}` and its objectwise comparison API; finite-connected preservation comes from the neutral slice/sheaf-pullback owners. |
| `Sites/Syntomic/Affine` | The canonical syntomic topology on `Over S` and its affine restriction. | `syntomicOverTopology`, `bigAffineSyntomicPrecoverage`, and `bigAffineSyntomicTopology`. |
| `Sites/Syntomic/StandardAffine` | The separate affine-slice pretopology generated by finite standard syntomic charts. | `Syntomic.StandardAffine.{covering,presieve,pretopology,topology}`, their computation/closure API, and the comparison with the canonical precoverage. |
| `Sites/Syntomic/All` | Convenience import for both syntomic affine-site layers and the big-slice sheaf API. | Default import when an application needs the canonical restriction, standard-chart presentation, and big syntomic functors. |
| `Sites/Etale/Basic` | The source-scheme functor of the small etale site. | `smallEtaleToScheme` and its pullback-preservation interface. |
| `Sites/Etale/Pullback` | Generic morphism-property base change on small etale sites. | `smallEtalePullback`. |
| `Sites/Etale/Affine` | The affine restriction of the big etale slice site. | `bigAffineEtalePrecoverage` and `bigAffineEtaleTopology`. |
| `Sites/Etale/Affine/Small` | Canonical recall of mathlib's small affine etale site. | `Scheme.AffineEtale`, `AffineEtale.Spec`, and `AffineEtale.topology`. |
| `Sites/Etale/Small` | Small-to-big étale relocalization, its continuity/cocontinuity and Kan-extension interfaces, sheaf inverse image/lower shriek, bundled topos morphism, objectwise computation, and exactness. | `Etale.SmallToBig.{hasFiniteConnectedLimits,Relocalization.preservesFiniteConnectedLimits}`, together with `relocalizationFunctor`, `inverseImage`, `morphismOfTopoi`, and `lowerShriekAdjunction`; neutral sheaf-pullback infrastructure supplies lower-shriek preservation. |
| `Sites/Etale/SmallToBig` | Cross-layer small/big étale morphisms of topoi and their factorization square. | `Etale.SmallToBig.smallMorphism`, `morphism_eq_comp_big`, `smallMorphism_comp_site`, and `smallMorphism_eq_comp_big`. |
| `Sites/Etale/Big` | Big étale slice functors and their sheaf-level inverse image, direct image, bundled topos projections, direct-image presentation comparisons, objectwise/naturality API, and lower shriek. | `Etale.Big.{inverseImage,morphismOfTopoi,lowerShriekAdjunction_via_morphism}` and the objectwise comparison API; finite-connected preservation comes from the neutral slice/sheaf-pullback owners. |
| `Sites/Etale` | Convenience import for the complete small-etale, affine-etale, and big-etale API. | Default import for arguments crossing those layers. |
| `Sites/Extension/Conditions` | The affine-presentation, closure, sheaf, and directed-affine-limit conditions internal to `Over S` and its full subcategories. | `Scheme.Over.HasAffinePresentation` and the layered `Scheme.Over.Extension.{ContainsAffineOpens,ContainsFinitelyPresentedAffines,IsZariskiSheaf,PreservesDirectedAffineLimits}` API. |
| `Sites/Extension/Zariski` | The existence-and-uniqueness interface for Zariski extensions. | `Scheme.Over.Extension.existsUniqueZariskiExtension`. |
| `Cover/Standard` | The five-way standard finite-affine-cover predicate. | `StandardTopology`, `AffineFamilyOver.Covers`, `StandardTopology.ChartCondition`, and `StandardTopology.IsCover`. |
| `Sites/Extension/Standard/Sheaf` | The standard finite-affine cover test for presheaves and its extension theorem. | `StandardTopology.overTopology`, `StandardTopology.Affine.coverFamily`, `IsSheaf`, and `extension_isSheaf`. |
| `Sites/Extension/Standard/Descent` | Directed-affine descent and eventual equality for standard finite-affine covers. | `StandardTopology.Affine.cover_exists_stage`, `Refinement.StageDescent`, `exists_stage`, and `eventually_equal`. |
| `Sites/Extension/Standard` | Convenience import for the standard-cover sheaf and descent layers. | Default import for applications needing both layers. |
| `Sites/Extension` | Convenience import for conditions and the Zariski and standard-cover extension APIs. | Default import for extension arguments. |
| `Cover/StandardOpen` | Explicit standard-open refinements of an affine open relative to an ambient affine-open cover; the refined finite family has an index universe independent of the ambient cover. | `Scheme.AffineOpenCover.StandardRefinement`, its `spec` and containment API, and `exists_standardRefinement`. |
| `Cover/AffineFamily` | Explicit finite affine families over one target and their componentwise base-change data. | `AffineFamilyOver`, `Refinement`, and `IsBaseChangeOf`. |
| `Cover/AffineFamily/AffineOver` | The objects, arrows, and presieve induced by a finite affine family in an affine slice. | `AffineOver.ofAffineFamilyObj`, `ofAffineFamilyMap`, and `ofAffineFamilyPresieve`. |
| `Cover/AffineFamily/Refinement` | Reindexing, composition, singleton, and affine-base-change constructors. | `AffineFamilyOver.ofFintype`, `comp`, `singleton`, and `pullback`. |
| `Cover/AffineFamily/Refinement/BaseChange` | Compatibility data for base-changed refinements. | `AffineFamilyOver.Refinement.IsBaseChangeOf`. |
| `Cover/AffineFamily/All` | Convenience import for the complete explicit finite-affine-family API. | Direct import when an application uses family operations and refinement base change together. |
| `Cover/Fppf` | Indexed and fixed-target presentations of covering families for the canonical fppf precoverage. | `Scheme.FppfCovering`, `FppfCover`, their pointwise/source specifications, and precoverage bridges. |
| `Cover/Fppf/Stability` | Isomorphism, indexed-composition, and pullback closure for concrete fppf covering families. | `fppfCovering_singleton_of_isIso`, `fppfCovering_comp`, and `fppfCovering_pullback`. |
| `Cover/Fpqc` | Indexed and fixed-target presentations of covering families for the canonical fpqc precoverage. | `Scheme.FpqcCovering`, `FpqcCover`, their finite-affine/source specifications, and precoverage bridges. |
| `Cover/Fpqc/Criteria` | Fine-grained local image-cover, affine-refinement, and point-neighborhood criteria for fpqc families. | `Scheme.Fpqc.Criterion.imageCover`, `Affine`, `Refinement`, `Neighborhood`, and their three short equivalence theorems. |
| `Cover/Fpqc/Stability` | Isomorphism, indexed-composition, and pullback closure for concrete fpqc covering families. | `fpqcCovering_singleton_of_isIso`, `fpqcCovering_comp`, and `fpqcCovering_pullback`. |

Dependency direction:

```text
ZariskiSite/Basic -> ZariskiSite/Pullback
ZariskiSite/Basic, CategoryTheory/Sites/Topos/ContinuousRightAdjoint/Computations
  -> Sites/Zariski/Big
ZariskiSite/Basic, Sites/AffineOver -> ZariskiSite/Affine/Basic/Big
ZariskiSite/Basic -> ZariskiSite/Affine/Basic/Small
Affine/Basic/Big, Affine/Basic/Small -> ZariskiSite/Affine/Basic
StandardZariskiCover, Cover/AffineFamily/AffineOver -> StandardZariskiCover/AffineFamily
StandardZariskiCover -> StandardZariskiCover/AffineOpen
StandardZariskiCover/AffineFamily, StandardZariskiCover/AffineOpen,
  ZariskiSite/Affine/Basic -> ZariskiSite/Affine/Cover/Basic
ZariskiSite/Affine/Cover/Basic -> ZariskiSite/Affine/Cover/Big,
  ZariskiSite/Affine/Cover/Small
ZariskiSite/Affine/Cover/Big, ZariskiSite/Affine/Cover/Small
  -> ZariskiSite/Affine/Cover -> ZariskiSite/Affine
Sites/AffineOver -> Sites/AffineOver/Pretopology -> Sites/Fppf
CategoryTheory/Sites/Topos/ContinuousRightAdjoint/Computations -> Sites/Fppf/Big -> Sites/Fppf
Sites/AffineOver, Mathlib proper-surjective morphisms -> Sites/Ph/Basic
Sites/Ph/Basic -> Sites/Ph/Sheaf -> Sites/Ph
Sites/AffineOver/Pretopology, Sites/Smooth/Basic -> Sites/Smooth/Affine
Sites/Smooth/Affine, CategoryTheory/Sites/Topos/ContinuousRightAdjoint/Computations
  -> Sites/Smooth/Big
Sites/AffineOver/Pretopology, Sites/Syntomic -> Sites/Syntomic/Affine
ZariskiSite/Basic, ZariskiSite/Pullback -> Sites/Zariski/Small
Sites/Zariski/Small, Sites/Zariski/Big -> Sites/Zariski/SmallToBig
Sites/Zariski/Small, Sites/Zariski/Big, Sites/Zariski/SmallToBig -> Sites/Zariski
Sites/Syntomic/Affine -> Sites/Syntomic/Basic
Sites/Syntomic/Basic, CategoryTheory/Sites/Pullback/FiniteConnectedLimits,
  CategoryTheory/Sites/Topos/ContinuousRightAdjoint/Computations -> Sites/Syntomic/Big
CategoryTheory/Sites/Topos/ContinuousRightAdjoint/Computations -> Sites/Etale/Big
Cover/AffineFamily, Sites/AffineOver -> Cover/AffineFamily/AffineOver
Cover/AffineFamily/AffineOver, Sites/Smooth/Affine -> Sites/Smooth/StandardAffine
Cover/AffineFamily/AffineOver, Sites/Syntomic/Affine -> Sites/Syntomic/StandardAffine
Cover/Fppf -> Cover/Fppf/Stability
Cover/Fpqc -> Cover/Fpqc/Stability
Cover/Fpqc -> Cover/Fpqc/Criteria
Etale/Basic -> Etale/Pullback, Etale/Affine -> Etale/Affine/Small
Etale/Basic, Etale/Pullback, Etale/Affine, Etale/Affine/Small -> Sites/Etale/Small
Sites/Etale/Small, Sites/Etale/Big -> Sites/Etale/SmallToBig
Etale/Basic, Etale/Pullback, Etale/Affine, Etale/Affine/Small, Sites/Etale/Small,
  Sites/Etale/Big, Sites/Etale/SmallToBig -> Sites/Etale

Limit/Preservation -> Extension/Conditions -> Extension/Zariski
Cover/AffineFamily, Morphism/Syntomic/Standard -> Cover/Standard
Cover/Standard, Extension/Zariski -> Extension/Standard/Sheaf
Cover/Standard, AffineFamily/Refinement/BaseChange -> Extension/Standard/Descent
Extension/Standard/Sheaf, Extension/Standard/Descent -> Extension/Standard
Extension/Conditions, Extension/Zariski, Extension/Standard -> Sites/Extension

Mathlib affine-open API, RingTheory/Localization/StandardOpenCover
  -> StandardZariskiCover/AffineOpen -> Cover/StandardOpen
Cover/AffineFamily -> AffineFamily/Refinement -> AffineFamily/Refinement/BaseChange
AffineFamily, Refinement, Refinement/BaseChange -> AffineFamily/All
```

Chapter 34 compatibility files should import the narrow leaf that owns the
particular site or finite-family construction; shared leaves do not import
`stacks_project.Chap34`.  In particular, fppf affine-slice applications should
import `Sites/Fppf`; applications needing only the big fppf sheaf functors or
their objectwise direct-image computation should import `Sites/Fppf/Big`.
Topology-agnostic affine-slice applications should
import `Sites/AffineOver/Pretopology`. Smooth and syntomic applications should
import their `Affine` leaf for the canonical restriction and their
`StandardAffine` leaf only when a finite standard-chart presentation is
required; no API identifies those topologies without a refinement theorem.
Applications using syntomic inverse image, direct image, lower shriek, or an
objectwise computation should import `Sites/Syntomic/Big` directly; `All`
combines that API with both affine-site layers.
For the Zariski case, `ZariskiSite/Affine/Basic` exposes the ambient restricted
comparison topologies under the explicit `...Restricted...` names, while
`ZariskiSite/Affine/Cover` owns the standard-cover pretopologies specified by
Definition 34.3.7.  This distinction prevents downstream arguments from
silently replacing finite distinguished-open covers by an arbitrary ambient
Zariski cover; use the comparison-membership theorems when such a passage is
actually needed. `StandardZariskiCover/AffineFamily` is deliberately below the
site layer, so standard-cover arguments in any affine slice can reuse its
finite-family and presieve construction without importing an affine Zariski
topology.

`ReasLib.AlgebraicGeometry` reexports `ZariskiSite/Affine`, `Sites/Zariski`,
`Sites/Etale`, and `Sites/Extension`, since these are complete application-facing site APIs.
It intentionally does not reexport `Cover/AffineFamily/All`: explicit finite
chart and refinement data is a construction-level dependency, analogous to
the non-reexported ideal-power cover layer, and direct import keeps ordinary
scheme developments from acquiring its pullback and finite-family machinery.

## Projective Bundles

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `ProjectiveBundle/Lift` | Concrete morphisms over a fixed base map and the identity lift used by the quotient owner. | `Scheme.ProjectiveBundle.Lift.{hom,fac}`, `Lift.identity`, and the `identity_hom` readout. |
| `ProjectiveBundle/Basic` | The explicit representation of invertible quotients after base change, together with the identity quotient and its target module. The presenting module is an ordinary explicit parameter, and the canonical scheme-module tensor product is inferred by the representation itself. | `Scheme.ProjectiveBundle.Representation`, `Representation.liftEquiv`, `Representation.isSeparated`, `tautologicalQuotient`, `tautologicalSheaf`, `tautologicalSheaf_isInvertible`, and the target-indexed invertibility instance. |
| `ProjectiveBundle/Section` | Identity-base specialization of the universal correspondence using an explicit projective-bundle representation. | `Scheme.ProjectiveBundle.{sectionLiftEquiv,sectionQuotient}` and their object/morphism readouts. |
| `ProjectiveBundle` | Convenience import for the complete projective-bundle API. | Default import for applications using both lifts and section quotients. |

Dependency direction:

```text
ProjectiveBundle/Lift -> ProjectiveBundle/Basic -> ProjectiveBundle/Section -> ProjectiveBundle
```

The generic target data belongs to `CategoryTheory.InvertibleQuotient`; projective-bundle
leaves do not restate it under a scheme-specific alias.  Applications with an arbitrary base
change use `Representation.liftEquiv`; applications with a section over its own base use
`sectionLiftEquiv` or its computed quotient `sectionQuotient`.  The category-independent
conormal object of such a quotient belongs to `Monoidal/InvertibleQuotient/Conormal`.

## Related Scheme Owners

| Entry point | Purpose |
| --- | --- |
| `QuasiCoherentAlgebra` | Quasi-coherent algebra sheaves and section/restriction APIs. |
| `RelativeSpectrum` | Relative-spectrum functors, representability, constructions, and base change. |
| `BigZariski/Subfunctor` | Open and covering subfunctors on the big Zariski site, including `RepresentsOpen.{mem_iff, mem_iff_existsUnique_lift, preimage}`, the proof-independent and pullback-stable API `IsZariskiOpen.{representingOpen, representingOpen_spec, map_mem_iff, map_mem_iff_existsUnique_lift, representingOpen_ι_mem, representingOpen_map, representingOpen_eq}`, `isZariskiOpen_iff_presheaf`, and `IsZariskiCover.sigmaDesc_isLocallySurjective`. Unique factorization is exposed propositionally, while the concrete factor itself remains Mathlib's canonical `IsOpenImmersion.lift` rather than a choice from membership. |
| `BigZariski/Representability` | Mathlib's `LocalRepresentability.{glueData, representableBy}` retains the concrete glued representing scheme and its `RepresentableBy` equivalence for an explicit open atlas. The `isRepresentable_of_*_subfunctors` theorems are source-facing Prop corollaries for callers that supply only existence of chart representations, so this layer never selects hidden chart data with a new public choice definition. |
| `Morphism/SchemeTheoreticImage` | Universal-property interface for a scheme-theoretic image factorization. |
| `LocallyClosedReduction` | Canonical reduced induced scheme on a bundled locally closed subset, with explicit carrier/support readouts and inference-facing reducedness and immersion instances. | `LocallyClosedReduction.{ambientOpen, coe_ambientOpen, closedSubset, coe_closedSubset, closedStructure, ideal, support_ideal, scheme, ιToAmbientOpen, ι}`, `range_ιToAmbientOpen`, `scheme_isReduced`, `ι_isImmersion`, and `range_ι`. |
| `Morphism/FunctionField` | Function-field maps and scalar structures induced by a morphism with an explicit generic-point comparison, plus dominant and finite-dominant specializations. |
| `Morphism/SchemeTheoreticImage/FunctionField` | Integrality of scheme-theoretic images and the canonical function-field extension of `toImage`. |
| `Module/RingedSpace` | Identity-on-data equivalence between `Scheme.Modules` and modules on the underlying ringed space. The functors, equivalence, and object/map readouts form the public API; raw object/map constructors and categorical law proofs stay private. Only the ambient equivalence carries a narrowly described `01BE` bridge tag; the canonical source owner remains the quasi-coherent module API. |
| `Module/Quasicoherent/RingedSpace` | Restriction of the presentation equivalence to quasicoherent modules. `ringedSpaceEquivalence` is the sole data owner; `toRingedSpace` and `fromRingedSpace` are its projections and inherit `IsEquivalence`. The objectwise property equivalence, direct object/map readouts, and componentwise identity readouts for the two reflexive ambient-inclusion comparisons form the companion API. Only the restricted equivalence carries a narrowly described `01BE` bridge tag; the mathematical source owners remain the canonical predicate, category, and inclusion declarations in `Module/Quasicoherent`. |
| `Module/FiniteLocallyFree` | Finite-local-freeness criteria for quasi-coherent scheme modules. |
| `Module/FinitePresentation` | Full subcategory of finitely presented modules on a scheme. |
| `Module/FinitePresentation/Gluing` | Categorical pullback of finitely presented module restrictions over opens. |
| `Module/LocallyProjective` | Affine-local projectivity and pullback stability for scheme modules. |

## Punctured And Doubled-Space Geometry

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `PuncturedSpectrum` and `PuncturedSpectrum/ClosedPoints` | The punctured spectrum of a local ring as explicit open-subscheme data, its concrete point constructor, and a reusable specialization-chain criterion for absence of closed points. | `PuncturedSpectrum.{puncturedOpen, scheme, point, point_val, closedPoints_scheme_eq_empty_of_specializes}`; the source-level existence theorem remains a proposition-valued consequence rather than a parallel `Nonempty` or `Exists` facade around `point`. |
| `PuncturedAffineSpace` | The reusable relative affine-space and polynomial-spectrum models, their origin/zero-section ideals, coordinate-puncture transport equation, global-sections comparison, and non-closedness/nonaffineness witnesses. | `PuncturedAffineSpace.{coordinateSpectrum, evalAtOriginAlgHom, evalAtOrigin, originIdeal, coordinateOrigin, affineSpace, coordinateModelIso, coordinateRingGlobalSectionsIso, puncturedOpen, globalSectionsComparison, zeroSection, origin}`, `mem_originIdeal_iff`, `coordinateModelIso.preimage_puncturedOpen`, the theorem family `globalSectionsComparison.{isIso_of_coordinates, isIso}`, and the symmetric pair `puncturedOpen_not_isAffine_of_coordinates`/`puncturedOpen_not_isAffine`. The `k`-algebra homomorphism is the canonical origin-evaluation owner; `evalAtOrigin` is its ring-hom view. The global-sections invertibility result is theorem-only while deferred, so no inverse is selected by typeclass search. `puncturedOpen_not_isClosed_of_coordinate` remains the generic obstruction owner. The transport equation is the canonical bridge between source-facing `Spec(k[xᵢ])` notation and Mathlib's relative `AffineSpace` object. |
| `PuncturedAffineSpace/CoordinateCover` | The canonical family of affine coordinate opens, the coordinate readout of the global-sections comparison, and the resulting cover of punctured affine space. | `PuncturedAffineSpace.{coordinateOnPuncture, globalSectionsComparison_coordinate, coordinateOpen, coordinateOpen_isAffineOpen, coordinateOpen_isOpenCover, coordinateOpenCover}`. `coordinateOpenCover` is built from the cover proof and is the shared owner for projective charts and matrix rows. |
| `PuncturedAffineSpace/Projectivization` | The ratio-coordinate chart construction and the local characterization of the canonical map to projective space. | `PuncturedAffineSpace.Projectivization.{coordinateMap, chartMap, chartMap_compatible}`, `PuncturedAffineSpace.{toProjectiveSpace, toProjectiveSpace_chartMap, toProjectiveSpace_preimage_basicOpen, toProjectiveSpace_toBase, toProjectiveSpace_surjective, IsProjectivization, existsUnique_projectivization}` and the generic `IsProjectivization` readouts. The canonical map is Mathlib's `Proj.fromOfGlobalSections`; local chart equations are the reusable specification, while canonical specializations are stable theorem companions and `toProjectiveSpace_surjective` is the named instance-facing consequence. |
| `PuncturedAffineSpace/AffinePlane` | The two-coordinate specialization with its origin-evaluation algebra map, two basic charts, overlap, global-sections comparison, and nonaffineness. | `PuncturedAffinePlane.{affinePlane, evalAtOriginAlgHom, evalAtOrigin, puncturedOpen, chartX, chartY, chartXY, globalSectionsComparison, globalSectionsComparison.isIso, puncturedOpen.coe_eq_compl_origin, not_isAffine}`. The specialized invertibility readout is an ordinary theorem forwarding the generic two-coordinate result, not a deferred global `IsIso` instance. |
| `Gluing/DoubleAlong.lean` | Generic doubling of a scheme along an open, with a public gluing datum and chart/fold/descent API; raw `GlueData'` construction and proof bridges are isolated under `DoubleAlong.Impl`. | `Scheme.{doubleAlong}` and `Scheme.DoubleAlong.{glueData, chartMap, chart, chartIso, overlapMap, overlap_isClosed, not_isSeparated_of_not_isClosed, isSeparated_of_isClosed, isSeparated_iff, CompatiblePair, restrictPair, descPair, homEquiv, desc, fold, chartComparison, chartMap_fold, fold_unique_chartMap}`; `CompatiblePair`/`descPair`/`homEquiv` are the reusable pair-level owner, while `desc` and the fold are source-facing specializations. `DoubleAlong.Impl.compatible` and `foldAgreement` remain the proof inputs consumed by the explicit morphism data. |
| `Gluing/DoubleAlong/PuncturedAffineSpace` | Affine space doubled along its punctured open, with explicit chart/overlap maps, the canonical chart-range isomorphism, fold readouts, and witness-free global-sections, nonaffineness, and nonseparatedness APIs. | `PuncturedAffineSpace.DoubleAlong.{scheme, chartMap, chartIso, chartComparison, overlapMap, overlapMap_opensRange, overlapMap_eq_secondChart, fold, chartMap_fold, globalSectionsComparison, globalSectionsComparison.isIso, not_isAffine_of_coordinate, not_isAffine, not_isSeparated_of_coordinate, not_isSeparated, chart_inf_not_isAffineOpen_of_coordinates, chart_inf_not_isAffineOpen}` together with `globalSectionsComparison.isIso_of_coordinate`. The nonempty-family invertibility result is theorem-only while deferred, so no inverse is selected by typeclass search. The overlap range and second-chart equation are reusable bridges to the intersection of the two affine charts. |
| `Gluing/DoubleAlong/AffineSpace` | Finite-dimensional affine space with doubled origin, explicit overlap/fold comparisons, a direct `1 < n` overlap API, and bundled irreducible-closed-set topology. | `DoubledOrigin.{scheme, chartMap, chartIso, chartComparison, overlapMap, overlapMap_opensRange, fold, chartMap_fold, globalSectionsComparison, globalSectionsComparison.isIso, not_isAffine, chart_inf_not_isAffineOpen_of_one_lt, infinite_irreducibleClosedSubsets, origin_mem_irreducibleClosed_iff}`. The positive-dimension invertibility readout is an ordinary theorem specialization, not a deferred `IsIso` instance. |

## Basis-Indexed Gluing

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Gluing/RelativeModule` | The explicit comparison morphism for locally identified module restrictions over nested opens. | `relativeGlueingComparison` and `relativeGlueingComparison_def`. |
| `Gluing/Basis/Basic` | Basis-indexed scheme gluing data, its realization predicate, and existence and uniqueness statements. | `BasisSchemeGluing`, `BasisSchemeGluing.Realizes`, and the two realization theorems. |
| `Gluing/Basis/QuasiCoherent` | The quasi-coherent module enhancement, local compatibility condition, realizations, and compatible isomorphisms. | `BasisQuasiCoherentGluing`, `RealizesWithModule`, `Realization`, and global-pair uniqueness. |
| `Gluing/Basis/StandardOpen` | Binary standard-open covers on the affine basis and their sheaf criterion, expressed through the generic unique-gluing predicate. | `AffineBasis.{obj, emptyObj, standardCover_iUnion_eq, standardCover, StandardGluing.{emptyCondition, glueCondition, empty, glue, iff, of_empty_of_glue}, isBasisSheaf_iff_standardGluing}` and `BasisCover.HasUniqueGluing`. |
| `Gluing/Basis` | Convenience import for the three basis-indexed layers. | Import when scheme/module gluing and affine-basis sheaf criteria are used together. |
| `Gluing` | Lightweight canonical scheme-gluing facade. | Mathlib remains the data owner for `GlueData.{glued, toLocallyRingedSpaceGlueData, isoLocallyRingedSpace}`; this facade tags and reexports those declarations for 01JC without aliases. Import `Gluing/Basis` or `Gluing/RelativeModule` directly for the later basis-indexed and module-comparison layers. |

Dependency direction:

```text
RelativeModule
Basic -> QuasiCoherent
Mathlib affine-open and basis-sheaf APIs -> StandardOpen
Mathlib scheme gluing -> Gluing
RelativeModule, Basic, QuasiCoherent, StandardOpen -> Basis -> Gluing
```

Relative `Proj` and other constructions that provide local models over a basis should depend on
these neutral leaves rather than on Chapter 27 paths.  Applications that only state local module
compatibility should import `Gluing/RelativeModule`; applications that construct global scheme and
module realizations should import `Gluing/Basis/QuasiCoherent`.
