# AlgebraicGeometry/RingedSpace/Module — Shared Library Architecture

This directory provides the reusable API for **sheaves of modules on ringed spaces**,
factored out of Stacks Project Chapters 17 and 31. Downstream chapters (18, 20, 21, 22, 24, 25,
31, ...) import from here rather than directly from chapter leaf files.

The Chap17-specific geometric facade rationale and reuse score are recorded in
[`TODO_API_QUALITY.md`](TODO_API_QUALITY.md); the generic owner rationale is linked there as well.

## File Map

| File | Provides | Key Declarations |
|------|----------|-----------------|
| `Basic.lean` | Core: module categories, sheafification, stalks, pushforward/pullback | `Modules X`, `PresheafModules X`, `moduleSheafification X`, `stalkModuleCat`, `f _*`, `f^*` |
| `Site.lean` | Canonical opens-site conditions for local module properties | `TopCat.addCommGrpHasWeakSheafifyOver`, `TopCat.addCommGrpWEqualsLocallyBijectiveOver`, and their iterated-slice instances |
| `Stalk.lean` | Stalkwise exactness criteria | `exact_iff_moduleStalkShortComplex_exact` |
| `Flat.lean` | Flat module sheaves | `IsFlatAt`, `IsFlat`, `IsFlat.atPoint`, `IsFlat.iff_forall_isFlatAt`, `IsFlat.of_forall_isFlatAt` |
| `Flat/Generators.lean` | Opens-site specialization of localized flat generators | `Modules.localizedGenerator`, `Modules.localizedGeneratorCoproducts`, `Modules.exists_epi_from_localizedGenerators`, `Modules.exists_epi_from_flat` |
| `Flat/LocalFactorization.lean` | Point-local finite-free factorization of relations | `Modules.FlatAt.existsFactorization`, `Modules.FlatAt.existsMatrixFactorization` |
| `FiniteFreeRetract.lean` | Point-neighborhood view of the generic local retract property | `RingedSite.FiniteFreeRetract.IsLocal.existsNeighborhood`, `RingedSite.FiniteFreeRetract.existsNeighborhood_of_isInvertible` |
| `FiniteFreeRetract/Flat.lean` | Flat finite-presentation specialization with no slice-site parameters | `Modules.existsNeighborhoodRetract` |
| `StalkwiseFree.lean` | Pointwise freeness of module stalks | `IsStalkwiseFree`, `isStalkwiseFree_iff` |
| `FlatMorphism.lean` | Flat morphisms of ringed spaces | `Hom.FlatAt`, `Hom.IsFlat`, `Scheme.Hom.isFlat_iff_flat` |
| `Flat/Point.lean` | Flatness of point inclusions | `pointInclusion_isFlat` |
| `TorDimension/Morphism.lean` | Finite Tor dimension for morphisms of ringed spaces | `Hom.FiniteTorDimensionAt`, `Hom.HasFiniteTorDimension` |
| `FlatOver.lean` | Relative flatness of a module along a ringed-space morphism | `relativeModule`, `targetStalkModule`, `flatOverAt`, `flatOver`, `flatOverAt_iff_relativeModule_isFlatAt`, `pullback_tensor_exact_of_flatOver` |
| `OpenSubspace.lean` | Modules and derived modules on open subspaces | `openSubspaceModuleCategory`, `moduleRestrictionToOpen`, `derivedRestrictionBetweenOpens` |
| `OpenSubspace/Category.lean` | Intrinsic module category on a restricted ringed space | categorical and derived instances |
| `OpenSubspace/Restriction.lean` | Underived restriction and nested-open comparisons | `moduleRestrictionBetweenOpens`, `restrictedMorphismToOpen_fac` |
| `OpenSubspace/Derived.lean` | Derived restriction and comparison/naturality API | `moduleRestrictionToOpenDerivedFactors`, `moduleRestrictionToOpenDerivedObjIsoRestrictedModuleDerivedOnOpen` |
| `Derived/StrictlyPerfect/Local.lean` | Open-cover local strict perfectness | `CochainComplex.IsLocallyStrictlyPerfect`, `cochainComplex_isLocallyStrictlyPerfect_iff_site` |
| `Derived/Bounded/Local.lean` | Symmetric local cohomological boundedness for complexes and derived modules | `CochainComplex.{IsLocallyBoundedAbove,IsLocallyBoundedBelow}`, `ModuleDerived.{IsLocallyBoundedAbove,IsLocallyBoundedBelow}` and their full subcategories, representative, restriction, and isomorphism API |
| `Derived/Pullback/InternalHom.lean` | Canonical derived-pullback/internal-Hom comparison | `modulePullbackDerived.InternalHom.{comparison,isIso_of_isPerfect,isIso_of_isFlat,isIso_of_finiteTorDimension}` |
| `Derived/Pullback/InternalHom/Stalk.lean` | Point-inclusion specialization of the derived internal-Hom comparison | `modulePullbackDerived.InternalHom.Stalk.{comparison,isIso_of_isPerfect,isIso_of_isPseudoCoherent}` |
| `Derived/PseudoCoherent/BoundedAbove.lean` | Local upper-bound criteria for pseudo-coherence | `CochainComplex.IsLocallyBoundedAbove.isMPseudoCoherent`, `ModuleDerived.IsLocallyBoundedAbove.isMPseudoCoherent`, `ModuleDerived.isMPseudoCoherent_of_isLE` |
| `Coherent.lean` | Coherent module sheaves and the opens-site specialization of the generic owner | `IsCoherent`, `Coh X` |
| `Quasicoherent.lean` | Quasicoherent module sheaves in the ringed-space presentation | `RingedSpace.quasiCoherentModuleProperty`, `RingedSpace.QCoh`, and `RingedSpace.QCoh.inclusion`. |
| `InternalHom/Coherent.lean` | Local finite-kernel and coherence consequences for internal Hom | `InternalHom.finiteKernelIsLocal`, `InternalHom.isCoherent` |
| `Annihilator.lean` | Thin ringed-space facade over the generic ringed-site annihilator owner, plus section bridges | `Annihilator.{action,subobject,ι,ι_comp_action,factors_iff,lift,mapIso}`, `annihilator`, `Ann(F)`; generic kernel API: `SheafOfModules.RingedSite.Annihilator` |
| `Annihilator/Quotient.lean` | Ringed-space bridge from `I ≤ Ann(F)` to generic quotient-module descent | `RingedSpace.IdealSheaf.{le_annihilator_iff,annihilator_isAnnihilated}`, `.Quotient.{descendOfLE,descendAnnihilator,forgetIsoOfLE,smul_projection_of_le}` |
| `Annihilator/Stalk.lean` | The stalk image ideal and its comparison with the module annihilator | `Annihilator.stalkIdeal`, `stalkIdeal_le`, `stalkIdeal_eq` |
| `Annihilator/Coherent.lean` | Coherence of the annihilator | `Annihilator.isCoherent` |
| `LocallyFree.lean` | Locally free module sheaves | `IsLocallyFree`, `IsFiniteLocallyFree`, `IsFiniteLocallyFreeOfRank`, finite-free and quasicoherence bridges |
| `ClosedImmersion.lean` | Closed-immersion property and compatibility aliases for the independently owned kernel ideal | `Hom.idealSheafSubobject`, `Hom.idealSheaf`, `Hom.idealSheafι`, `IsClosedImmersion`; canonical kernel data lives in `RingedSpace/IdealSubobject/Kernel` |
| `Invertible.lean` | Canonical monoidal invertibility and trivial module sheaves | `MonoidalCategory.isInvertibleObject`, `IsTrivial` |
| `Rank/Invertible.lean` | Rank-one versus invertibility on ringed spaces | `rankOne_of_isInvertible`, `rankOne_iff_isInvertible`, `rankOne_of_tensorRightEquivalence` |
| `RegularSection.lean` | Regular global sections | `regularSectionHom`, `IsRegularSection` |
| `Regularity.lean` | Regular, Koszul-regular, `H_1`-regular, and quasi-regular ideal sheaves | `idealQuotientSupport`, `IsGeneratedByIdealSectionFamilyOn`, and the four `Is*RegularIdealSheaf` classes |
| `TensorUnit.lean` | Canonical monoidal-unit bridge, including its explicitly constructed reverse morphism | `unitIsoTensorUnit`, `tensorUnitToUnitModule` |
| `TensorPower.lean` | Tensor powers (ℕ-indexed) and comparison with ambient monoidal tensor powers | `TensorPower.{functor, sheaf, map, zero, succ, map_zero, map_succ, oneIso, monoidalComparison}`, together with `monoidalComparison.{inv, iso}` for the structural reverse map and bundled isomorphism; the recursion specializes `CategoryTheory.MonoidalCategory.tensorPowerWithDegreeZero` at `unitModule` |
| `TensorPower/Multiplication.lean` | Degree addition and multiplication of nonnegative tensor powers | `TensorPower.{one, mul, addIso}`; `addIso` specializes the generic specified-zero concatenation isomorphism |
| `TensorPower/Comparison.lean` | Comparisons of nonnegative tensor powers | `TensorPower.{mapIso, oneIsoCongr, mulIso}` |
| `TensorPower/Graded.lean` | Graded tensor algebras | `TensorPower.{gradedObject, gradedObjectFunctor, mon, monFunctor}` is the canonical Mathlib `Mon (GradedObject ...)` surface, with `monFunctor_comp_forget`; `TensorPower.graded` retains the sectionwise `GradedAlgebraSheaf` presentation used by local-section APIs, and `mon_X_eq_graded` bridges their underlying graded objects |
| `InvertiblePower.lean` | Integral autoequivalence powers of invertible module sheaves | `InvertiblePower.sheaf`, `InvertiblePower.sheaf_def`, and `L ^⊗ n` |
| `InvertiblePower/Comparison.lean` | Coherence for integral tensor powers | `InvertiblePower.{zeroIso, rightSuccIso, oneAddIso, succIso, negOneIso, addIso}` |
| `GradedSections.lean` | Graded global sections of tensor powers and their twists | `GradedSections.{degree, twistedDegree, mul, smul, ring, twisted}` |
| `InvertiblePowerIso.lean` | Compatibility import for the former graded-sections owner | re-exports `GradedSections.lean` without a parallel API |
| `TopSections.lean` | Global sections and unit morphisms from values over `⊤` | `topOpenRestriction`, `sectionFromTop`, `sectionsEquivTop`, `topSectionMorphism`, `topSectionMorphism_map`, `unitSectionFromTop` |
| `GlobalSections.lean` | Ordinary module-valued global sections | `globalSectionsRing`, `moduleGlobalSectionsFunctor`, and its additive instance |
| `GlobalSections/Free.lean` | Global sections of free module sheaves | `moduleGlobalSectionsUnitIso`, `moduleGlobalSectionsFreeIsoFinsupp`, `moduleGlobalSectionsFreeIsoPi`, free-generator computation rules |
| `GlobalSections/Invertible.lean` | Evaluation pairings for global sections of a module and its internal-Hom dual | `GlobalSections.evaluationLinearMap`, `GlobalSections.evaluationLinearEquivOfBijective` |
| `Point.lean` | Modules over a ringed point and their top-open value | `RingedPoint.Module.{topEquivalence, equivalence, functor, sheaf, topValueIso}` |
| `Point/Monoidal.lean` | Strong-monoidal structure of the point-module functor | `RingedPoint.Module.{topEquivalenceFunctorIso, tensorNatIso, tensorIso, unitIso}` |
| `Pullback/Monoidal.lean` | Explicit and compatibility strong-monoidal data for module pullback along a ringed-space morphism | `Hom.presheafCore` specializes `SheafOfModules.Pullback.presheafCore`; `Hom.{pullbackCoreMonoidalOf, pullbackMonoidalOf, pullbackUnitIsoOf, pullbackUnitComparisonOf, pullbackTensorNatIsoOf, pullbackTensorIsoOf, pullbackTensorComparisonOf}` consume that supplied core. `presheafCoreMonoidal` and the old `pullbackMonoidal`/comparison names are canonical compatibility projections over the representably-flat certificate gate. |
| `Associated.lean`, `Associated/Functor.lean`, `Associated/Adjunction.lean` | Associated module sheaves over a global-sections map and their geometric-sections adjunction | `Associated.{pointMap, functor, obj, geometricSectionsFunctor, adjunction}` |
| `Associated/Monoidal.lean` | Strong-monoidal structure inherited from point modules and pullback | `Associated.{functorMonoidal, tensorNatIso, tensorIso, unitIso}`; its pullback input still uses the compatibility wrapper and is the next explicit-core migration boundary |
| `Associated/FiniteProjective.lean` | Associated sheaves and global sections restricted to finite projectives and finite-free retracts | `FiniteProjective.{obj_mem,associated,globalSections,adjunction,equivalence}`, and the canonical equivalence instances |
| `Derived/GlobalSections.lean` | Derived module-valued global sections | `Module.Derived.GlobalSections.functor`, `RΓ(X)` |
| `HigherDirectImage.lean` | Functorial higher direct images of module sheaves and their injective-resolution model | `Hom.higherDirectImageModuleFunctor`, `Hom.higherDirectImageModule`, `Hom.HigherDirectImage.isoHomologyPushforward` |
| `Cohomology.lean` | Sheaf cohomology on an open or on the whole ringed space | `moduleCohomologyOnOpen`, `moduleCohomology` |
| `Cohomology/Map.lean` | Functorial maps on module-valued cohomology. | `moduleCohomologyMap` and `moduleCohomologyMap_def` |
| `Underlying.lean` | Underlying additive sheaf/presheaf functors of module sheaves | `moduleUnderlyingSheaf`, `moduleUnderlyingPresheaf`, `moduleUnderlyingPresheafIso` |
| `Cech.lean` | Čech complexes and cohomology of module sheaves | `moduleCechComplexFunctor`, `moduleCechCohomologyFunctor`, `moduleCechCohomology` |
| `Sections/Basic.lean` | Section rings, additive section objects, and scalar restriction on open and global module sections | `sectionsRingOnOpen`, `moduleSectionsEvaluationFunctor`, its additive/monomorphism/zero-morphism instances, `moduleSectionsOnOpen`, `moduleSectionsModuleOnOpen`, `moduleGlobalSections`, `moduleGlobalSectionsModule` |
| `Sections/Tensor.lean` | Pure tensors of global module sections and their monoidal naturality | `tensorSection`, `topSectionMorphism_tensorSection`, `sectionsMap_tensorSection`, `tensorSection_assoc`, `tensorSection_braiding` |
| `Pullback/Sections.lean` | Pullback of compatible module sections | `Hom.globalSectionsPullback`, `Hom.pullbackSections`, `Hom.pullbackSections_naturality` |
| `Pullback/Invertible.lean` | Preservation of invertible module sheaves by pullback | `Hom.pullback_isInvertible` |
| `Stalk/Tensor.lean` | Tensor products and module stalks | `Tensor.Stalk.comparison`, `comparison_isIso`, `comparison_naturality`, germ formulas |
| `GeneratingSections/Tensor.lean` | Global generators of tensor products | `GeneratingSections.tensor`, `tensor_isFiniteType`, `nonempty_tensor` |
| `Derived/Sections.lean` | Derived sections, open hypercohomology, and derived scalar restriction, using the shared derived-category instance owners | `moduleDerivedSectionsAtOpen`, `moduleSectionsAtOpenDerivedUnit`, `moduleOpenHypercohomology`, `moduleCohomologyAtOpenFunctor` |
| `Derived/Cohomology.lean` | Module-valued open cohomology and its underlying-sheaf computation. | `moduleCohomologyAtOpen` and `moduleCohomologyAtOpenForget_obj_eq_underlyingSheafCohomology` |
| `Derived/Cohomology/Dimension.lean` | Open-section specializations of the generic right-derived cohomological-dimension API | `ModuleCohomology.{HasDimensionLE,HasFiniteDimension,PreservesCoproducts}`, `Module.HasFiniteCohomologicalDimension`, and their expansion theorems |
| `Derived/Compact/LocalizedGenerator.lean` | The canonical degree-zero localized generator and its compactness criterion | `ModuleDerived.localizedGenerator`, `ModuleDerived.LocalizedGenerator.isCompactObject` |
| `Derived/Perfect/Bounded.lean` | Uniform cohomological boundedness of perfect objects on quasi-compact ringed spaces | `ModuleDerived.IsPerfect.{bounded,boundedAbove,boundedBelow}` |
| `Derived/Perfect/Compact.lean` | Relative and ambient compactness of perfect objects | `ModuleDerived.IsPerfect.{isCompactOnBoundedBelow,isCompactObject}` |
| `Derived/ProjectionFormula.lean` | Canonical derived projection-formula mates, natural in the pushed-forward object | `ModuleDerived.ProjectionFormula.{mate,mateNatTrans,leftMate,leftMateNatTrans}` |
| `Derived/Perfect/ProjectionFormula.lean` | Invertibility and functorial isomorphisms for perfect and finite locally free coefficients | `ModuleDerived.IsPerfect.{isIso_mate,projectionFormulaNatIso,isIso_leftMate,leftProjectionFormulaNatIso}`, `IsFiniteLocallyFree.projectionFormulaNatIso` |
| `HigherDirectImage/ProjectionFormula.lean` | Degreewise finite-locally-free projection formula | `Hom.HigherDirectImage.projectionFormula` |
| `Sections.lean` | Convenience import for ordinary, tensor, and derived section layers | all entries from the three preceding leaves |
| `Algebra/Category/ModuleCat/Sheaf/GeneratedSubobject.lean` and `GeneratedSubobject/Stalk.lean` | Neutral owners for subobjects generated by local sections and their stalk formula | `Subobject.generatedBySections`, `Subobject.stalkRange_generatedBySections` |
| `Skyscraper.lean` | Skyscraper module sheaves and the point-pullback adjunction; the point-module equivalence is reused from `Point.lean` because `pointRingedSpace x` is definitionally `RingedPoint.of (X.presheaf.stalk x)` | `RingedSpace.Module.{pointPullbackFunctor, Skyscraper.functor, Skyscraper.atPoint, Skyscraper.adjunction, Skyscraper.stalkMapOfSpecializes, IsSkyscraper}` |
| `Support.lean` | Supports of sections and sheaves | `moduleSupport`, `moduleSectionSupport` |
| `NonvanishingLocus.lean` | Stalkwise nonvanishing loci | `sectionNonvanishingLocus` |
| `NonvanishingOpen.lean` | Nonvanishing opens of invertible-module sections | `sectionNonvanishingOpen`, `sectionOverHom` |
| `Derivation.lean` | Convenience import for generic ringed-site derivations | `RelativeDerivation`, `Der[φ ; F]` |
| `Differentials.lean` | Convenience import for generic ringed-site differentials | `relativeDifferentials`, `Ω(φ)`, `relativeDifferential` |
| `NaiveCotangent.lean` | Ringed-space specialization of the two-term naive cotangent complex | `RingedSpace.naiveCotangent`, `RingedSpace.naiveCotangent_d_negOne_zero`, `NL[f]` |
| `NaiveCotangent/InverseImage.lean` | Site-level inverse-image compatibility for the naive cotangent complex | `NaiveCotangent.InverseImage.isIsomorphic`, `NaiveCotangent.InverseImage.Comparison.map` |
| `Koszul.lean` | Ringed-space facade for the generic presheaf and ringed-site Koszul complex | `Koszul.{differential,complex,complexOfSections}` |
| `FinitePresentation/FilteredColimit.lean` | Geometric finite-cover criterion for categorical finite presentability | `SheafOfModules.IsFinitePresentation.isFinitelyPresentable` |
| `Basis/SectionFamilies.lean` | Module-linear pushforward families on two bases | `RingedSpace.Module.BasisPushforwardHomFamily.LinearFamily`, `.existsUniquePushforwardHom`, `.ofHom`, `.toHom`, `.homEquiv` |
| `AlgebraSheaf.lean` | Stable entry point for algebra constructions | the algebra, power, and sequence owners below |
| `AlgebraSheaf/Tensor.lean` | Tensor algebra presheaf and sheaf | `TensorAlg.{presheaf, functor, sheaf, map, ι, unit}` and `T(ℱ)` |
| `AlgebraSheaf/Symmetric.lean` | Symmetric algebra presheaf and sheaf | `SymmetricAlg.{presheaf, functor, sheaf, map, ι, unit}` and `Symm(ℱ)` |
| `AlgebraSheaf/Exterior.lean` | Exterior algebra presheaf and sheaf | `ExteriorAlg.{presheaf, functor, sheaf, map, ι, unit}` and `Λ(ℱ)` |
| `AlgebraSheaf/ExteriorPower.lean` | Exterior powers and their generic local-property instances | `ExteriorPower.{presheaf, functor, sheaf, map}`, `RingedSite.ExteriorPower.{top_rankOne,top_isInvertible}`, and `Λ[n] F` |
| `AlgebraSheaf/SymmetricPower.lean` | Symmetric powers and their ordinary commutative grading | `SymmetricPower.{presheaf, functor, sheaf, map, one, mul, graded, gradedMap, gradedFunctor}` and `Sym[n] F` |
| `AlgebraSheaf/{ExteriorPower,SymmetricPower}/Sequence.lean` | Right-exact power sequences | `sequence`, `sequenceCompEqZero`, `sequence_exact`, `sequence_epi`, `sequence_exact_and_epi` |
| `AlgebraSheaf/Stalk.lean` | Stalk comparisons for algebra sheaves | `TensorAlg.Stalk.comparison`, `SymmetricAlg.Stalk.comparison`, `ExteriorAlg.Stalk.comparison`, their `IsIso` instances and naturality |
| `AlgebraSheaf/Pullback.lean` | Pullback comparisons for algebra sheaves | `{TensorAlg,ExteriorAlg,SymmetricAlg}.Pullback.{comparison, comparison_isIso, comparison_naturality, natTrans}` |

## Design Principles

1. **Put the owner at the lowest natural layer**: algebraic and arbitrary-site statements live in
   `ReasLib/Algebra` or the generic `SheafOfModules.RingedSite` namespace. `RingedSpace` files add
   only opens-site specializations, geometric notation, and genuinely topological bridges.

2. **One concept per file**: Each file owns one mathematical concept. Downstream imports
   exactly what it needs.

3. **Short names via namespaces**: Use `SheafOfModules.IsFlat` not
   `SheafOfModules.IsFlat_sheaf_of_modules_on_ringed_space`. Iff lemmas use `.iff_*` suffix.

4. **Minimize forced parameters**: require object-level structure such as `[Closed F]` when only
   one internal Hom is used; do not force a global `MonoidalClosed` instance. Shared structural
   hypotheses remain section variables when every declaration genuinely uses them.

5. **Reuse the existing presheaf owner**: each concrete algebra construction owns an explicit
   `X.PresheafModules`, then applies mathlib's `PresheafOfModules.sheafification`. Do not add a
   second record whose fields merely reproduce `PresheafOfModules`.

   These constructions intentionally expose their underlying objects in `X.Modules`; this layer
   does not claim an additional bundled sheaf-of-algebras structure that has not been formalized.

6. **Use mathematical relations on public surfaces**: a stalk comparison along a point relation
   takes `h : x ⤳ x'`; it does not force consumers to convert this to
   `x' ∈ closure ({x} : Set X)`.  Closure-membership forms are compatibility implementation
   details only.

7. **Separate comparison data from invertibility proofs**: define the canonical comparison
   morphism explicitly. A named `IsIso` instance is appropriate only after its proof is complete;
   while the proof is deferred, expose an ordinary theorem or an explicit-certificate constructor
   so typeclass search cannot feed unfinished evidence into non-`Prop` `Iso` data.

8. **Score reuse by the owner layer, not by syntactic brevity**: a statement is well integrated
   when its algebraic core is in `ModuleCat` or its topology-independent form is in
   `SheafOfModules.RingedSite`; a `RingedSpace` leaf should only specialize that owner or add a
   genuinely point/open-dependent bridge. Chapter files should normally be tagged `#check`
   indices into those owners.

9. **One canonical instance owner**: infer monoidal, symmetric, stalk, and local-property
   instances from their shared owner. A local `letI` is reserved for either a documented
   definitional-equality pin at a scalar-change boundary or the narrow bridge that installs an
   explicitly supplied data owner as the class-shaped input required by a generic constructor;
   it must not reconstruct an ambient canonical instance or hide a deferred choice.

10. **Keep comparison prerequisites honest**: the generic internal-Hom coherence theorem accepts
    invertibility of the canonical restriction comparison, or the corresponding functor-level
    preservation property.  It is not an unconditional arbitrary-site theorem.  A future
    `overFunctor` producer must first construct the canonical lax-monoidal and left-projection-
    formula data for sheafification over a slice; these are non-Prop data and must not be hidden by
    `sorry` or an arbitrary chosen isomorphism.

11. **Do not confuse tensor-algebra multiplication with commutative multiplication**: for an
    arbitrary module sheaf, concatenated tensor powers form a generally noncommutative graded
    algebra.  The `GradedSections.mul_comm` and `GComm*` owners therefore retain
    `[isInvertibleObject L]`; the braiding alone is not a quotient by word permutations.  The
    weaker graded-monoid and global-function-algebra APIs remain available for every `L`.

## Dependency Graph

```
Topology/Sheaves/Abelian/Over.lean ←── Site.lean
Basic.lean ←── Coherent.lean
    │
    └────────── Stalk.lean
    ↑
    ├── Flat.lean
    │   ├── Flat/Generators.lean (specializes the generic ringed-site generator property)
    │   └── Flat/LocalFactorization.lean (specializes the generic flat criterion at one point)
    ├── FiniteFreeRetract.lean
    │   └── FiniteFreeRetract/Flat.lean
    ├── StalkwiseFree.lean
    ├── FlatMorphism.lean ←── Flat/Point.lean
    ├── FlatOver.lean
    ├── OpenSubspace.lean
    │   ├── OpenSubspace/Category.lean
    │   ├── OpenSubspace/Restriction.lean
    │   └── OpenSubspace/Derived.lean
    ├── Derived/StrictlyPerfect/Local.lean
    ├── Coherent.lean
    ├── InternalHom/Coherent.lean
    ├── Annihilator.lean
    │   ├── Annihilator/Quotient.lean
    │   ├── Annihilator/Stalk.lean
    │   └── Annihilator/Coherent.lean
    ├── Invertible.lean
    ├── TensorUnit.lean ←── TensorPower.lean
    │   ├── TensorPower/Comparison.lean
    │   └── InvertiblePower.lean (uses the generic categorical integral-power owner)
    │       ├── InvertiblePower/Comparison.lean
    │       └── GradedSections.lean
    │           └── InvertiblePowerIso.lean (compatibility import)
    ├── TopSections.lean
    ├── GlobalSections.lean ←── GlobalSections/Free.lean
    │                         └── Derived/GlobalSections.lean
    ├── HigherDirectImage.lean ←── HigherDirectImage/ProjectionFormula.lean
    │                              ↑
    │                Derived/Perfect/ProjectionFormula.lean
    │                              ↑
    │                    Derived/ProjectionFormula.lean
    ├── Cohomology.lean
    │   └── Cohomology/Map.lean
    ├── Underlying.lean ←── Cech.lean
    ├── Sections/Basic.lean ←── Derived/Sections.lean ←── Derived/Cohomology.lean
    │                          ├── Derived/Cohomology/Dimension.lean
    │                          └── Sections.lean
    ├── Sections/Tensor.lean ────────────────────────────────┘
    ├── Pullback/Sections.lean
    ├── Pullback/Invertible.lean
    ├── Stalk/Tensor.lean ←── GeneratingSections/Tensor.lean
    ├── [neutral] Algebra/Category/ModuleCat/Sheaf/GeneratedSubobject.lean
    │             └── GeneratedSubobject/Stalk.lean
    ├── Skyscraper.lean
    ├── RegularSection.lean
    ├── Regularity.lean
    ├── Support.lean
    ├── NonvanishingLocus.lean ←── NonvanishingOpen.lean
    ├── Derivation.lean (imports the generic ringed-site owner)
    ├── Differentials.lean (imports the generic ringed-site owner)
    ├── NaiveCotangent.lean
    │   └── NaiveCotangent/InverseImage.lean
    ├── Koszul.lean (facade over the generic presheaf and ringed-site owners)
    ├── FinitePresentation/FilteredColimit.lean
    ├── AlgebraSheaf/Tensor.lean
    ├── AlgebraSheaf/Symmetric.lean
    ├── AlgebraSheaf/Exterior.lean
    ├── AlgebraSheaf/ExteriorPower.lean
    │   └── ExteriorPower/LeftTensor.lean
    │       └── ExteriorPower/Sequence.lean
    └── AlgebraSheaf/SymmetricPower.lean
        └── SymmetricPower/LeftTensor.lean
            └── SymmetricPower/Sequence.lean
```

The compactness leaves form a second, acyclic layer over derived sections:

```text
CategoryTheory/Abelian/Functor/CohomologicalDimension.lean + Derived/Sections.lean
  -> Derived/Cohomology/Dimension.lean
     + Flat/Generators.lean + Derived/Basic.lean
       -> Derived/Compact/LocalizedGenerator.lean

Derived/Perfect.lean + Mathlib derived t-structure
  -> Derived/Perfect/Bounded.lean
     + Derived/Cohomology/Dimension.lean
     + CategoryTheory/Preadditive/CompactObject/Relative.lean
       -> Derived/Perfect/Compact.lean
```

`Derived/Compact/LocalizedGenerator.lean` owns actual degree-zero data, built from
`Modules.localizedGenerator` and `DerivedCategory.singleFunctor`.  The perfect-object leaf instead
owns theorem API.  In particular, `IsCompactObjectOn (t.plus : ObjectProperty _) K` tests
coproducts in the ambient derived category whose apex is bounded below; it does not replace that
mathematics by coproduct preservation inside the full subcategory `D⁺`.

The three algebra-construction leaves feed the two focused geometric comparison leaves:

```
AlgebraSheaf/{Tensor,Symmetric,Exterior}.lean
    ├── AlgebraSheaf/Stalk.lean
    └── AlgebraSheaf/Pullback.lean
```

AlgebraSheaf.lean imports the three algebra owners, the three power owners, and the two power-
sequence leaves. Each constructor owner re-exports its standard preservation-property instances,
so typeclass search behaves symmetrically for algebras and powers; the focused property leaves
remain separately importable at the generic ringed-site layer. Stalk and pullback comparisons are
focused leaves: importing a constructor does not force either comparison theory, while downstream
users can import the exact comparison file directly.

`Derived/StrictlyPerfect/Local.lean` depends on `OpenSubspace/Restriction.lean` for the
canonical open-subspace restriction functor and on the ringed-site local strict-perfectness leaf
for its opens-site bridge.

The reusable owners underlying the four convenience entries above are
`Algebra/Category/ModuleCat/Sheaf/RingedSite/{Derivation,Differentials}.lean` and
`AlgebraicGeometry/RingedSite/Module/ChangeOfRings.lean`. They do not import any chapter file.

`GlobalSections/Invertible.lean` imports the ordinary global-sections, top-section, and tensor
section leaves. It deliberately contains no scheme-specific base-change hypothesis: such hypotheses
belong to the downstream theorem that proves its evaluation map bijective.

`Flat/Generators.lean` is only the opens-site facade. The reusable object property and its
`ContainsZero`, finite-coproduct, and `HasEpiCover` instances live in
`Algebra/Category/ModuleCat/Presheaf/Flat/Generators.lean`. Likewise,
`FiniteFreeRetract/Flat.lean` exposes a short point-neighborhood theorem while the local-property
criterion remains in the generic ringed-site owner.

Pullback section data is defined for arbitrary ringed-space morphisms in
`Pullback/Sections.lean`. The locally ringed-space leaf
`LocallyRingedSpace/Module/NonvanishingOpen.lean` adds precisely the stalk-local statement that
nonvanishing loci and their associated opens commute with pullback.

## Migration Guide (Chapters → Shared Lib)

| Old location | New location |
|--------------|--------------|
| `Definition_17_17_3.lean` (`IsFlatAt`) | `Module/Flat.lean` |
| `Definition_17_17_1.lean` (IsFlat) | `Module/Flat.lean` |
| `Lemma_17_17_6.lean` (localized structure module is flat) | `Algebra/Category/ModuleCat/Presheaf/Flat/Localization.lean` |
| `Lemma_17_17_7.lean` (localized generators and flat covers) | `Algebra/Category/ModuleCat/Presheaf/Flat/Generators.lean`, `Module/Flat/Generators.lean` |
| `Lemma_17_17_11.lean` (point-local finite-free factorization) | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Flat/Criteria.lean`, `Module/Flat/LocalFactorization.lean` |
| `Lemma_17_18_3.lean` (local finite-free retract) | `Module/FiniteFreeRetract/Flat.lean` |
| `Lemma_28_20_2.lean` (stalkwise-free condition) | `Module/StalkwiseFree.lean` |
| `Definition_17_12_1.lean` (IsCoherent) | `Module/Coherent.lean` |
| `Definition_17_14_1.lean` (finite local freeness and quasicoherence bridges) | `Module/LocallyFree.lean` |
| `Lemma_17_4_4.lean`, `Definition_17_4_5.lean`, `Lemma_17_4_6.lean` (generated subsheaves) | `Algebra/Category/ModuleCat/Sheaf/GeneratedSubobject.lean`, `Algebra/Category/ModuleCat/Sheaf/GeneratedSubobject/Stalk.lean` |
| `Definition_17_20_1.lean` (FlatAt, Hom.IsFlat) | `Module/FlatMorphism.lean` |
| `Lemma_17_20_2.lean` (exact pullback along a flat morphism) | `Module/FlatMorphism.lean` |
| `Definition_17_20_3.lean` (relative flatness over a target) | `Module/FlatOver.lean` |
| `Lemma_17_20_4.lean` (exactness of pullback followed by relative-flat tensor) | `Module/FlatOver.lean` |
| `Chap20/Open_subspace_module_core.lean` | `Module/OpenSubspace.lean` and its three focused leaves |
| `Chap20/20_11_0_1.lean` | `Module/Underlying.lean` and `Module/Cech.lean` |
| `Chap20/Sections_on_open.lean` | `Module/Sections/Basic.lean`, `Module/Derived/Sections.lean`, and `Module/Sections.lean` |
| `Chap20/Lemma_20_11_2.lean` (module-cohomology forgetful comparison) | `Module/Derived/Cohomology.lean` |
| `Chap20/Example_20_50_2_Core.lean` | `Module/Complex/StrictlyPerfect/{Local,Dualizable,Closed}.lean` |
| `Definition_17_25_1.lean` (IsTrivial) | `Module/Invertible.lean` |
| `Lemma_17_25_2.lean` (inverse criteria and local finite-free retracts) | `CategoryTheory/Monoidal/Invertible.lean`, `CategoryTheory/Monoidal/Invertible/Closed.lean`, `Module/FiniteFreeRetract.lean` |
| `Lemma_17_25_3.lean` (pullback of invertible modules) | `Module/Pullback/Invertible.lean` |
| `Lemma_17_25_4.lean` (rank one versus invertibility) | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Rank/Invertible.lean`, `RingedSpace/LocallyRinged.lean`, `Module/Rank/Invertible.lean` |
| `Lemma_17_25_5.lean` (tensor products and internal-Hom duals) | `Algebra/Category/ModuleCat/Sheaf/Invertible.lean` |
| `TensorPowerSheaf.lean` | `Module/TensorPower.lean` |
| `Chap27/Lemma_27_12_{1,3,4}.lean` (degree-one, functorial, additive, and multiplicative tensor-power comparisons) | `Module/TensorPower/Comparison.lean` |
| `AlgebraSheafConstructions.lean` (400 lines) | `Module/AlgebraSheaf.lean` and its leaf modules |
| `Lemma_17_4_3.lean` (tensor products of global generators) | `Module/GeneratingSections/Tensor.lean` |
| `Lemma_17_16_1.lean` (tensor products commute with stalks) | `Module/Stalk/Tensor.lean` |
| `Lemma_17_21_1.lean` (exterior and symmetric powers) | `Module/AlgebraSheaf/{ExteriorPower,SymmetricPower}.lean` |
| `Lemma_17_21_2.lean` (algebra sheaves and stalks) | `Algebra/Category/ModuleCat/Presheaf/AlgebraStalk.lean`, `Module/AlgebraSheaf/Stalk.lean` |
| `Lemma_17_21_3.lean` (pullback of algebra sheaves) | `Module/AlgebraSheaf/Pullback.lean` |
| `Lemma_17_21_4.lean` (power sequences) | `Module/AlgebraSheaf/{ExteriorPower,SymmetricPower}/Sequence.lean` |
| `Lemma_17_21_5.lean` (local properties of powers) | `Algebra/Category/ModuleCat/Sheaf/RingedSite/{TensorPower,ExteriorPower,SymmetricPower}/Properties.lean` |
| `Lemma_17_21_6.lean` (local properties of algebras) | `Algebra/Category/ModuleCat/Sheaf/RingedSite/{TensorAlgebra,ExteriorAlgebra,SymmetricAlgebra}/Properties.lean` |
| `Lemma_17_22_6.lean` (local finite-kernel model and coherence of internal Hom) | `Algebra/Category/ModuleCat/Sheaf/RingedSite/{FiniteKernel,InternalHom/Coherent}.lean`, `Module/InternalHom/Coherent.lean` |
| `Definition_17_23_1.lean`, `17_23_1_1.lean`, `Lemma_17_23_{2,4}.lean` (annihilator, stalks, and coherence) | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Annihilator.lean`, `Module/Annihilator.lean`, `Module/Annihilator/{Stalk,Coherent}.lean` |
| `Lemma_17_23_3.lean` (quotient-module descent from `I ≤ Ann(F)`) | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Ideal/Quotient/Module.lean`, `Module/Annihilator/Quotient.lean` |
| `Definition_17_25_6.lean` (integral tensor powers) | `CategoryTheory/Monoidal/InvertiblePower.lean`, `Module/{InvertiblePower,InvertiblePower/Comparison}.lean` |
| `Definition_17_25_7.lean` (graded and twisted section objects) | `Algebra/Module/GradedNatInt.lean`, `Module/GradedSections.lean` |
| `Definition_17_24_{1,2}.lean` (Koszul differential, complex, and finite section families) | `Algebra/Category/ModuleCat/{Presheaf,Sheaf/RingedSite}/Koszul.lean`, `Module/Koszul.lean` |
| `Lemma_17_22_8.lean` (finite presentation and filtered colimits) | `Algebra/Category/ModuleCat/Sheaf/FinitePresentation/FilteredColimit.lean`, `Module/FinitePresentation/FilteredColimit.lean` |
| `SectionNonvanishingLocus.lean` | `Module/NonvanishingLocus.lean` |
| `Lemma_17_25_10.lean` (nonvanishing opens) | `Module/NonvanishingOpen.lean` |
| `Remark_17_25_11.lean` (pullback of nonvanishing opens) | `Module/Pullback/{Sections,Invertible}.lean`, `LocallyRingedSpace/Module/NonvanishingOpen.lean` |
| `Remark_17_22_9.lean` (global sections and filtered colimits) | `Topology/Counterexamples/TwoClosedPoints.lean` |
| `Definition_28_26_1.lean` (ample invertible modules) | `Scheme/Module/Ample.lean` |
| `Definition_17_5_1.lean` (supports) | `Module/Support.lean` |
| `Definition_17_28_1.lean` (derivations) | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Derivation.lean`; `Module/Derivation.lean` is only a convenience import |
| `Definition_18_33_3.lean`, `Lemma_18_33_2.lean` (relative differentials) | `Algebra/Category/ModuleCat/Sheaf/RingedSite/Differentials.lean` |
| `Definition_17_31_{1,6}.lean`, `Definition_18_35_1.lean` (naive cotangent complexes) | `Module/NaiveCotangent.lean` |
| `Lemma_17_31_3.lean`, `Lemma_18_35_3.lean` (inverse image of naive cotangent complexes) | `Module/NaiveCotangent/InverseImage.lean` |
| `Lemma_17_22_3.lean` (restriction/coextension adjunction) | `AlgebraicGeometry/RingedSite/Module/ChangeOfRings.lean` |
| `Lemma_17_22_4.lean` (internal Hom and stalks) | `Module/Stalk/InternalHom.lean` |
| `Definition_17_23_1.lean`, `17_23_1_1.lean`, `Lemma_17_23_2.lean` (annihilator sheaves and stalk ideals) | `Module/Annihilator.lean`, `Module/Annihilator/Stalk.lean`, `Module/IdealStalk.lean` |
| `Lemma_20_52_1.lean` (top-open section and unit-morphism helpers) | `Module/TopSections.lean` |
| `Lemma_20_52_1.lean` (finite free global-sections comparison) | `Module/GlobalSections/Free.lean`, `Algebra/Module/FiniteFree.lean` |
| `Lemma_20_53_1.lean` (compact degree-zero localized generator) | `Module/Derived/Compact/LocalizedGenerator.lean` and `Module/Derived/Cohomology/Dimension.lean` |
| `Lemma_20_53_2.lean` (compactness of perfect objects) | `Module/Derived/Perfect/{Bounded,Compact}.lean`, `CategoryTheory/Preadditive/CompactObject/Relative.lean` |
| `Lemma_33_30_1.lean` (global-sections evaluation pairing) | `Module/GlobalSections/Invertible.lean` |
| `Lemma_29_33_2.lean` (pure tensor sections) | `Module/Sections/Tensor.lean` |
| `Remark_31_14_11.lean` (structure-module/tensor-unit bridge) | `Algebra/Category/ModuleCat/Sheaf/TensorUnit.lean` |
| `Lemma_6_30_17.lean` (linear two-basis pushforward families) | `Module/Basis/SectionFamilies.lean` |
| `Definition_31_14_6.lean` (regular sections) | `Module/RegularSection.lean` |
| `Definition_31_20_2.lean` (regular ideal sheaves) | `Module/Regularity.lean` |
| `Definition_6_27_1.lean` (skyscraper module sheaves) | `Module/Skyscraper.lean`, `RingedSpace.Module.Skyscraper.atPoint` |
| `Lemma_6_27_2.lean` (module skyscraper stalks) | `Module/Skyscraper.lean`, `RingedSpace.Module.Skyscraper.stalkMapOfSpecializes` |
| `Lemma_6_27_3.lean` (module stalk–skyscraper adjunction) | `Module/Skyscraper.lean`, `RingedSpace.Module.Skyscraper.adjunction` |
