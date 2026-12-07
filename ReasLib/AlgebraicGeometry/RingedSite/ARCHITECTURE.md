# Ringed-Site ReasLib Architecture

This directory owns reusable ringed-site and module-sheaf infrastructure.  Files under
`stacks_project/Chap18` are source-labelled facades: they may import these owners and add typed
`#check` entries, but ReasLib must never import a chapter file.

The public APIs use three independent kinds of universes whenever the mathematics permits it:

- object and morphism universes for each site;
- a common coefficient universe for ring-valued sheaves;
- an independent module universe for module-valued constructions.

An equality of universes is retained only where a Mathlib construction itself imposes it.  Such
boundaries should be visible in the lowest relevant owner, not repeated as local `letI` blocks in
chapter files.

For the Chap17 reusable-module decisions behind these boundaries, see
[`ModuleCat/Sheaf/RingedSite/API_DESIGN_MEMORY.md`](../../Algebra/Category/ModuleCat/Sheaf/RingedSite/API_DESIGN_MEMORY.md).

## Ringed-Site Core

| Layer | Module | Primary owner | Purpose |
|---|---|---|---|
| Base | `Basic.lean` | `RingedSite`, `RingedSite.Hom` | heterogeneous ringed sites, identity, and composition |
| Commutative presentation | `CommRing.lean` | `Hom.ofInverseImageMap`, `Hom.ofPullback` | construct a morphism from an inverse-image commutative-ring map |
| Slice object | `Localization.lean` | `RingedSite.localization` | the ringed site on `C / U` |
| Slice morphism | `Localization/Morphism.lean` | `Hom.localization`, `localizationPushforwardIso` | localize a site-presented morphism at an object |
| Relocalization | `Localization/Relocalization.lean` | relocalization morphisms | functoriality for arrows between slice objects |
| Induced morphism | `Localization/Induced.lean` | `localizationToposHom`, `localizationAt` | the induced morphism after choosing `U ⟶ f(V)` |
| Ambient squares | `Localization/AmbientSquare.lean` | `Localization.AmbientSquare.square`, `Localization.RelocalizationSquare.square` | reusable full `2`-commutative squares for 04J1 |
| Sheaf restriction | `Localization/Sheaf.lean` | localized restriction and relocalization comparisons | coefficient-neutral sheaf transport on slices |
| Local morphisms | `LocalHom.lean` | `Hom.IsLocal`, `IsLocal.UnitsSquareCartesian` | locality of the canonical inverse-image structure map |
| Local composition | `LocalHom/Composition.lean` | `Hom.IsLocal.comp` | locality under heterogeneous composition |
| Points and stalk rings | `CategoryTheory/Sites/Point/MorphismOfSites.lean`, `Stalk.lean` | `Point.comapOfMorphismOfSites`, `Hom.pointMap`, `Hom.stalkMap` | coefficient-generic point transport followed by the commutative stalk-ring specialization |
| Pointwise locality | `LocalHom/Point.lean` | point/stalk bridges | compare bundled locality with local ring maps |

Import `Basic` for the abstract category, `CommRing` for inverse-image presentations, and the
smallest `Localization/*` or `LocalHom/*` leaf that owns the needed construction.  The
commutative-presentation constructors are coefficient-universe polymorphic; callers should not
rebuild them using local adjoint instances.

## Ring Objects and Ring-Valued Sheaves

| Layer | Module | Primary owner | Purpose |
|---|---|---|---|
| Internal rings | `Algebra/Category/Ring/Internal.lean` | `Functor.mapRing`, `mapRingOfFiniteProductsAdjunction` | map internal rings along braided functors; lift natural transformations, natural isomorphisms, and adjunctions; expose identity/composition coherence without call-site instances |
| Ring-valued sheaves | `Algebra/Category/Ring/Sheaf/Internal.lean` | `Sheaf.InternalRing.equivalence` | explicit conversions and an equivalence between `RingCat`-valued sheaves and internal rings |
| Rings on topoi | `CategoryTheory/Sites/Topos/InternalRing.lean` | `MorphismOfTopoiIn.ringInverseImage`, `ringDirectImage`, `ringAdjunction` | canonical inverse/direct image functors for ring-valued sheaves, their adjunction, lifted direct-image transformations/isomorphisms, forgetful comparisons, and identity/composition coherence |
| Sheaf-local maps | `Algebra/Category/Ring/Sheaf/LocalHom.lean` | `Sheaf.LocalHom.IsLocal` | coefficient-polymorphic objectwise unit reflection |

Both conversions are explicit data.  The reverse conversion reconstructs the ring structure and
restriction `RingHom`s sectionwise, while ring laws, naturality, the sheaf condition, and
equivalence coherence remain proof debt.  `fromInternalForgetIso`, `fromToIso`, and `toFromIso`
are the reusable comparison owners; downstream code should not reopen the sectionwise
construction.

## Topos and `2`-Categorical Layers

| Layer | Module | Primary owner | Purpose |
|---|---|---|---|
| Presented topos | `Topos.lean` | `Hom.toMorphismOfTopoi`, `Hom.IsRingedEquivalence` | underlying topos morphism of a site presentation |
| Underlying sheaf | `Topos/StructureSheaf.lean` | `Hom.underlyingStructureSheaf`, `underlyingInverseImageMap` | forget ring structure on the structure sheaf and its map |
| Arbitrary morphism | `Topos/Hom.lean` | `ToposHom`, `ToposHom.comp` | an underlying topos morphism with its canonical inverse-image structure-ring map; identity and composition use the ring-inverse-image coherence API |
| Direct presentation bridge | `Topos/Hom.lean` | `ToposHom.Direct.IsRingCompatible`, `ToposHom.ofDirectImage` | validate a direct-image presentation against the canonical internal-ring lift, then retain only its inverse-image adjoint mate |
| Site presentation bridge | `Topos/HomOfSite.lean` | `Hom.toToposHom` | embed a ringed-site morphism into canonical `ToposHom` through the checked direct presentation |
| Arbitrary `2`-cells | `Topos/TwoMorphism/Arbitrary.lean` | `ToposHom.TwoMorphism`, `ToposHom.TwoIso` | ring-valued structure compatibility, its underlying-sheaf consequence, vertical/horizontal composition, and whiskering |
| Squares | `Topos/TwoMorphism/Square.lean` | `ToposHom.LaxCommSquare`, `ToposHom.CommSquare` | store a forward or invertible `2`-cell with four edges |
| Site-presented `2`-cells | `Topos/TwoMorphism/Basic.lean` | `Hom.TwoMorphism` | compatibility specialized to `RingedSite.Hom` |
| Site-presented composition | `Topos/TwoMorphism/Composition.lean` | identity and vertical composition | small compatibility layer for presented maps |
| Forgetful comparison | `Topos/Forget.lean` | `Functor.pushforwardUnderlyingIso` | direct image after forgetting ring structure |
| Underlying localization | `Topos/Localization.lean` | `localizedUnderlyingInverseImageMap` | slice localization for the underlying map of a presented morphism |

Use `Topos/Hom` and `Topos/TwoMorphism/Arbitrary` for genuinely arbitrary ringed-topos maps.
The primitive structure map is always `f⁻¹𝒪_Y ⟶ 𝒪_X`; the direct map
`𝒪_Y ⟶ f_*𝒪_X` is a derived adjoint mate, never independent structure.  Use `HomOfSite` only at
the presentation boundary.  A commuting square should expose its four edges and chosen `TwoIso`
through `ToposHom.CommSquare`; an `IsIsomorphic` proposition is not a replacement for reusable
comparison data.

## Module Sheaves

| Layer | Module | Primary owner | Purpose |
|---|---|---|---|
| Module category | `Module/Basic.lean` | `RingedSite.ModuleCat` | modules over the structure sheaf in an independent universe |
| Underlying sheaf | `Algebra/Category/ModuleCat/Sheaf/Underlying.lean` | `SheafOfModules.toTypeSheaf` | the conservative type-valued forgetful functor used to reflect canonical comparison isomorphisms |
| Presheaf base change | `Algebra/Category/ModuleCat/Presheaf/BaseChange.lean` | `PresheafOfModules.BaseChange.map`, `natTrans`, `compatible` | topology-free scalar extension of sections with identity/composition coherence |
| Section images | `Algebra/Category/ModuleCat/Sheaf/Subobject.lean` | `SheafOfModules.Subobject.{sections, sectionsIso}` | sectionwise image submodules, their canonical source-section equivalence, and restriction/monotonicity API |
| Object localization | `Algebra/Category/ModuleCat/Sheaf/Localization*.lean` | `Localization.lowerShriek`, `restriction`, `directImage` | the coefficient-generic adjoint triple `j_! ⊣ j^* ⊣ j_*` and exactness of `j_!` |
| Commutative localization view | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Localization.lean` | `RingedSite.Localization.lowerShriek`, `restriction`, `directImage` | thin commutative-ringed-site spelling with the site inferred from `𝒪` |
| Ideal sections | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Ideal.lean` | `IdealSheaf.{sections, sectionsIso}` | ideal-valued specialization of the generic subobject section image and its source-section equivalence |
| Ideal quotients | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Ideal/Quotient*.lean` | `IdealSheaf.Quotient.{projection, desc}`, `IdealSheaf.TargetQuotient`, `IdealSheaf.IsAnnihilated.descend` | sectionwise quotient presheaves, genuine sheafification, its universal eliminator, induced quotient maps, and module descent |
| Annihilator | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Annihilator.lean` | `RingedSite.Annihilator.{action, subobject, factors_iff, lift, hom_ext}` | kernel of the canonical scalar-action map, with a reusable factorization and uniqueness API independent of points |
| Canonical tensor | `Algebra/Category/ModuleCat/Sheaf/Monoidal/Ringed.lean` | `moduleMonoidalCategory`, `moduleSymmetricCategory` | canonical base/slice symmetric monoidal structures and fixed-ring monoidal sheafification |
| Picard groups | `CategoryTheory/Monoidal/Picard.lean`, `Algebra/Category/ModuleCat/Sheaf/Picard.lean` | `MonoidalCategory.PicardGroup`, `SheafOfModules.RingedSite.PicardGroup` | generic tensor-invertible classes, concrete representatives and comparison isomorphisms, functorial maps/equivalences, and the thin ringed-site specialization |
| Tensor operations | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Tensor*.lean` | `moduleTensor`, `Tensor.Exact`, property-specific `tensor` APIs | stable notation-free operations, exactness, restriction comparisons, and fine-grained property closure |
| Abstract principal-parts interface | `Algebra/Category/ModuleCat/Sheaf/RingedSite/PrincipalParts.lean` | `SheafOfModules.RingedSite.PrincipalParts.universalOperator`, `desc`, `desc_unique`, `representsDifferentialOperators` | presentation-independent consequences of a supplied `CorepresentableBy`; this owner does not construct a principal-parts sheaf or assert corepresentability |
| Principal-parts construction | `Algebra/Module/PrincipalParts/{RingHom,RingHom/**}.lean`, `Algebra/Category/ModuleCat/Presheaf/PrincipalParts{,/**}.lean`, `Algebra/Category/ModuleCat/Sheaf/RingedSite/PrincipalParts/{Construction,Sheafification}.lean` | `PrincipalParts.RingHom.module`, `PresheafOfModules.PrincipalParts.presheaf`, `SheafOfModules.RingedSite.PrincipalParts.homAddEquiv`, `representingIso`, `corepresentation`, `DifferentialOperators.isCorepresentable`, `PrincipalParts.comparison` | explicit-ring-map algebra and topology-free presheaf assembly followed by the actual sheafified model, additive representing isomorphism, and existence theorem under the construction's sheafification typeclasses |
| Stalks | `Algebra/Category/Ring/Sheaf/Point.lean`, `Algebra/Category/ModuleCat/Sheaf/RingedSite/Stalk.lean` | `Point.stalkCommRing`, `Point.stalkRing`, `Point.sheafModuleStalkFunctor`, `Point.moduleStalkFunctor`, `Point.moduleStalk` | one canonical commutative stalk ring; universe-polymorphic module stalks; exactness, additivity, and finite-(co)limit instances; and the sheafification comparison |
| Rank | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Rank*.lean` | `SheafOfModules.IsFiniteLocallyFreeOfRank` | coefficient-generic fixed-rank owner with ringed-site cover and invertibility specializations |
| Finite-free retracts | `Algebra/Category/ModuleCat/Sheaf/RingedSite/FiniteFreeRetract.lean` | `FiniteFreeRetract.localProperty`, `IsLocal` | local object property, retract stability, and split-map characterization |
| Square-zero lifts | `Algebra/Category/ModuleCat/Sheaf/RingedSite/{KernelIdeal,SquareZeroExtension}.lean` | `KernelIdeal.{subobject, sectionsIso}`, `SquareZeroExtension.Lift` | categorical kernel ideals, their componentwise ordinary-kernel identifications, and derivation-controlled algebra lifts |
| Direct image | `Module/Pushforward.lean` | `Hom.modulePushforward` | module direct image |
| Inverse image | `Module/Pullback.lean` | `Hom.modulePullback` | module inverse image |
| Adjunction | `Module/Adjunction.lean` | pullback-pushforward adjunction | canonical adjunction without call-site instance rebuilding |
| Commutative pullback | `CommRing/Pullback.lean` | `inverseImageStructureSheaf`, `inverseImageStructureSheafMap` | structure-level commutative presentation and `f⁻¹𝒪`, `f^♯`; independent of module theory |
| Pullback composition | `Module/Pullback/Composition.lean`, `CommRing/Pullback/Composition.lean` | module-composition isomorphisms and structure-map formulas, respectively | coherent heterogeneous composition at the correct abstraction layers |
| Pushforward composition | `Module/Pushforward/Composition.lean` | pushforward composition comparison | canonical direct-image composition |
| Equivalence | `Module/Equivalence.lean` | `modulePullback_isEquivalence` | module categories under a ringed equivalence |
| Intrinsic properties | `Module/Intrinsic.lean` | preservation/reflection `_iff` lemmas | locally free, finite type, quasicoherent, coherent, and related properties |
| Flatness | `Module/Flat.lean` | `Hom.IsFlat`, `isFlat_iff_isFlatHom` | exactness and commutative-presentation flatness |
| Termwise-flat complexes | `Module/Complex/Flat.lean` | `CochainComplex.IsTermwiseFlat` | degreewise flatness over a commutative ringed site, using the canonical monoidal instance without a caller-supplied structure parameter |
| Higher direct image | `Module/HigherDirectImage.lean` | `higherDirectImageModule` | universe-polymorphic `R^i f_*` and its map |
| Closed immersions | `Module/ClosedImmersion.lean` | closed-immersion module comparison | module transport along a closed immersion |
| Stalk comparison | `Module/Pullback/Stalk.lean` | `pullbackStalkComparison`, `pullbackStalkComparisonNatTrans` | scalar-extension comparison data and its invertibility, reusing the low-level `Point.moduleStalkFunctor` owner without selecting `asIso` from proof debt |
| Tensor and internal Hom | `Module/Pullback/{Monoidal,InternalHom}.lean` | monoidal and internal-Hom comparisons | pullback compatibility in an independent module universe |
| Formal base change | `Module/BaseChange.lean` | `CommSq`, `BaseChange.comparison`, `BaseChange.mateIso`, `PullbackPresentation.isoOfPushforwardIso` | canonical four-site comparison maps, mates of explicit isomorphisms, and equality-free pullback-presentation base change in an independent module universe |
| Site-presented base change | `Module/BaseChange/OfSites.lean` | `FinalSquare.ModuleLift` | an explicit module-linear lift of the site Beck--Chevalley map; finality is transferred through the conservative underlying-sheaf functor |
| Morphism lower shriek | `Module/LowerShriek.lean` | `Hom.moduleLowerShriek`, `moduleLowerShriek.adjunction` | heterogeneous extension by zero for a ringed-site morphism in an independent module universe |

The notation `f⁻¹𝒪` and higher-direct-image notation is globally scoped at its
canonical owner.  Chapter files should open the relevant scope rather than defining local
notation.  A `letI` that merely reconstructs an adjoint, additive, or exact instance is treated as
an owner-design defect.

Sectionwise scalar restriction is different: an `Algebra (O₁.obj X) (O₂.obj X)` or restricted
module action is indexed by an explicit structure map `O₁ ⟶ O₂`, which its endpoint types do not
remember.  `SectionScalars.lean` exposes named section actions for clients that need them, but the
principal-parts pipeline does not depend on that adapter: it passes the ring map explicitly through
`PrincipalParts.RingHom`, whose private scalar choices are confined to the algebraic boundary.
Likewise, the sheafification comparison supplies the two ring maps and their commuting-square
equality directly to `PrincipalParts.RingHom.BaseChange.map`; it does not install either composite
action in the sheaf layer.

For a fixed commutative ring sheaf, tensor and symmetry are canonical and consumers should rely
on inference.  Two boundaries remain deliberately explicit: a monoidal structure on
sheafification while simultaneously changing a raw coefficient presheaf to its sheafification,
and `MonoidalClosed` data for internal Hom.  Neither should be synthesized from proof debt.

For localization at an object, names follow adjunction direction: `lowerShriek` is the genuine
left adjoint `j_!`, while `directImage` is the right adjoint `j_*`.  Chapter-facing aliases must
not conflate these two functors.  The commutative bridge only changes presentation; all data and
coherence remain owned by the coefficient-generic module-sheaf layer.

## Derived Modules and Global Sections

| Layer | Module | Primary owner | Purpose |
|---|---|---|---|
| Module localization | `Module/Localization.lean` | `localizedRestriction` | ordinary restriction to a localized ringed site |
| Complex base | `Module/Complex/Basic.lean` | canonical `CategoryWithHomology` instances | homology infrastructure below the derived layer |
| Complex localization | `Module/Complex/Localization.lean` | `localizedRestrictionComplex` | restriction of cochain complexes without derived dependencies |
| Derived base | `Module/Derived/Basic.lean` | `ModuleDerived`, `ModuleQis` | unbounded derived module categories and derived functors |
| Derived localization | `Module/Derived/Localization.lean` | `localizedRestrictionDerived` | exact restriction and `j[U]⁻¹` |
| Derived invertibility | `Module/Derived/Invertible.lean` | `ModuleDerived.locallyShiftedInvertible`, `ModuleDerived.LocallyShiftedInvertible` | local shifted-invertibility as an isomorphism-stable object property and full subcategory |
| Derived adjunction | `Module/Derived/Adjunction.lean` | derived pullback-pushforward adjunction | canonical derived adjunction |
| Flat model | `Module/Derived/Flat.lean` | `modulePullbackDerived_exactIso` | exact model under an explicit flatness assumption |
| Composition | `Module/Derived/{Pullback,Pushforward}/Composition*.lean` | canonical composition comparisons | coherent derived composition |
| Strict perfectness | `Module/Complex/StrictlyPerfect*.lean` | `IsStrictlyPerfect`, `IsLocallyStrictlyPerfect` | representative and local owners |
| Perfect complexes | `Module/Complex/Perfect.lean` | `CochainComplex.IsPerfect` | local strictly-perfect models below the derived layer |
| Perfect derived modules | `Module/Derived/Perfect*.lean` | `ModuleDerived.IsPerfect` and characterization/retract/triangle APIs | representatives and derived closure properties |
| Pseudo-coherence | `Module/Derived/PseudoCoherent*.lean` | `IsMPseudoCoherent`, `IsPseudoCoherent` | representative and local approximation interfaces |
| Tor dimension | `Module/Derived/TorDimension*.lean` | `HasTorAmplitudeIn`, `LocallyHasFiniteTorDimension` | global and local Tor bounds |
| Global sections | `Module/GlobalSections/Basic.lean` | `globalSectionsRing`, `moduleGlobalSectionsFunctor` | ordinary sections over heterogeneous sites and an independent module universe |
| Computation and naturality | `Module/GlobalSections/{Computation,Naturality}.lean` | `ModuleSections.pushforwardNat`, `ringHom_app`, `map_π` | named objectwise formulas and the reusable pushforward transformation |
| Derived sections | `Module/GlobalSections/Derived*.lean` | `ModuleSections.Derived`, `DerivedAt`, `derivedPushforwardNat`, `RΓ` | canonical derived sections, evaluation at a degree, and pushforward naturality |

There is no `Module/Derived/Perfect/SitePresentation.lean`; bundled perfectness is the owner.
Import the narrow leaf matching the desired property, and use the aggregate files only when a
consumer genuinely needs the complete family.

## Differentials and Cotangent Infrastructure

| Layer | Module | Primary owner | Purpose |
|---|---|---|---|
| Free algebra presentations | `CategoryTheory/Sites/AlgebraicSheaf/FreeAlgebra.lean` | `CategoryTheory.Sheaf.FreeAlgebra`, `FreeAlgebra.Presentation` | universe-polymorphic free commutative algebra sheaves, reusable scoped notation, evaluation, and the canonical locally-surjective polynomial presentation |
| Differentials | `Module/Differentials.lean` | module of differentials and universal map | ringed-site differential calculus |
| Conormal sequence | `Module/Differentials/Conormal.lean` | conormal map and exactness statements | reusable presentation-independent sequence |
| Naive cotangent | `Module/NaiveCotangent.lean` | `NaiveCotangent.obj`, `NaiveCotangent.Presentation.complex`, `NaiveCotangent.d_negOne_zero` | explicit two-term complex and 08TV differential formula |
| Functoriality | `Module/NaiveCotangent/{Functoriality,Morphism}.lean` | canonical maps of complexes | functorial data, not existential comparison claims |
| Presentation changes | `Module/NaiveCotangent/Presentation/*.lean` | `Presentation.Hom.map`, `Presentation.Hom.Conormal`, homotopy, source change, transitivity | fine-grained comparison infrastructure |
| Inverse image | `Module/NaiveCotangent/InverseImage.lean` | `NaiveCotangent.InverseImage.{Conormal,Differentials,Comparison}`, `NaiveCotangent.InverseImage.isIsomorphic` | compatibility with ringed-site pullback |

## Dependency Direction

```text
Algebra/Category/Ring/Internal
  ├─> Algebra/Category/Ring/Sheaf/Internal
  └─> CategoryTheory/Sites/Topos/InternalRing

RingedSite/Basic
  ├─> RingedSite/CommRing
  ├─> RingedSite/Localization/*
  └─> RingedSite/Topos
        ├─> Topos/StructureSheaf
        ├─> CategoryTheory/Sites/Topos/InternalRing ─> Topos/Hom ─> Topos/HomOfSite
        └─> Topos/TwoMorphism/{Arbitrary,Square}

Module/Basic
  ├─> Module/{Pushforward,Pullback,Adjunction}
  ├─> Module/GlobalSections/*
  └─> Module/Derived/Basic
        ├─> Module/Derived/{Adjunction,Flat,Localization,Invertible}
        ├─> Module/Derived/{StrictlyPerfect,PseudoCoherent,TorDimension}*
        └─> Module/Derived/Perfect*

ReasLib/* ─X─> stacks_project/Chap18/*
stacks_project/Chap18/* ─> the smallest reusable ReasLib owner
```

## Open Boundary

The site-presented 04J0/04J1 squares are reusable full `ToposHom` squares.  Internal rings now
have reusable natural-transformation, natural-isomorphism, adjunction, identity, and composition
coherence; ring-valued sheaves on a topos consequently have canonical inverse/direct image
functors and a canonical adjunction.  `ToposHom` uses the inverse-image structure map as its only
primitive ring datum, while site/localization/reduction presentations enter through an explicit
ring-compatibility predicate.

Full 04IF/04J8 localization of an arbitrary `ToposHom` remains open at the geometric
presentation boundary: construct the localized morphism between the category-of-elements
presentations and identify its underlying slice-topos adjunction with
`LeftExactAdjunction.localization`.  The generic algebraic part is no longer missing:
direct-image transformations and isomorphisms lift canonically to ring-valued sheaves, and
`ToposHom.TwoMorphism` records the structure-ring square before forgetting to type-valued
sheaves.

The formal module base-change layer owns its canonical comparison map before any invertibility
claim.  `BaseChange.comparison` is the mate of an explicit square of module pullbacks;
`PullbackPresentation` specializes this construction when the horizontal maps are presented by
inverse-image structure sheaves. Its primary `isoOfPushforwardIso` accepts an arbitrary natural
isomorphism between the reverse direct-image composites; strict equality of composite ringed-site
morphisms is only the `baseChangeIso` specialization. `BaseChange.mateIso` consumes this explicit
isomorphism directly, so its inverse data does not depend on a deferred `IsIso` proof.

A commutative square of underlying site functors does not determine a module base-change map:
the four structure-ring maps must also be compatible.  `FinalSquare.ModuleLift` therefore stores
the module pullback square and identifies its forgotten comparison with
`CatCommSq.BeckChevalley.comparison`. Site finality then proves `IsIso` for the named module map by
reflection, without using that deferred proof to manufacture inverse data. The remaining geometric boundary is to
construct `ModuleLift` or `PullbackPresentation` from concrete continuous/cocontinuous site
presentations and their structure-sheaf compatibility; source facades must keep that datum
explicit until such a producer exists.
