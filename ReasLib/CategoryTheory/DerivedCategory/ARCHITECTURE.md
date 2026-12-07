# Derived Category Shared Library — Architecture

## Location

```
ReasLib/Algebra/Homology/          — chain-complex and homotopy-category level
ReasLib/CategoryTheory/DerivedCategory/ — derived-category level
```

Both roots are under the single `stacks_project` lean_lib in `lakefile.toml`.

## Design Principles

1. **Mathematical owner, not chapter label.** Every file is named for the mathematical object
   it owns, never for a Stacks tag, item number, or chapter.

2. **Layer separation.** Complex → HomotopyCategory → DerivedCategory. Each layer only imports
   from lower layers and Mathlib.

3. **No Chap* imports.** Shared-lib modules never import source-facing `stacks_project.Chap*` files.
   Source files import from the shared lib, not the reverse.

4. **Minimal promotion.** Only declarations with demonstrated cross-chapter reuse (measured by
   downstream import count) are promoted. Item-local proof helpers stay in Chap13.

5. **sorry-allowed for Prop proofs.** This is pre-PROOF infrastructure. Non-trivial proof
   obligations use `sorry`. Existing complete proofs from the source are preserved.

6. **Bridge to Mathlib.** Where Mathlib already provides a canonical owner (e.g., `DerivedCategory.Plus`),
   we don't redefine — we bridge and provide notation/characterization theorems.

7. **Boundedness belongs to its source layer.** A quasi-isomorphism property on `K⁺`, `K⁻`, or
   `Kᵇ` lives under `HomotopyCategory`; its localization functor lives under
   `DerivedCategory`; and an additive induced functor lives under `Functor`.

8. **Chosen derived categories are typeclass inputs.** A public API involving `DerivedCategory C`
   takes `[HasDerivedCategory.{w} C]` at the appropriate morphism universe.  It must not silently
   install `HasDerivedCategory.standard C`; that construction is reserved for proof-local work
   whose result does not expose a derived category.

9. **Quotient descent before inverse choice.** When a concrete presentation maps bijectively to a
   canonical Hom-set but bijectivity is not yet proved, reusable constructions first descend to
   the presentation quotient.  They do not choose an inverse image from a placeholder existence
   proof.  Deferred quotient well-definedness is Prop-valued proof debt, not deferred payload.

## Import Hierarchy

```
Mathlib.*
  │
  ├─ ReasLib.Algebra.Homology.CochainComplex.Bounded
  │     └─ Bounded.Exact
  ├─ ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution
  │     └─ ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison
  ├─ ReasLib.Algebra.Homology.CochainComplex.Truncation.LowerResolution
  │     ├─ LowerResolution.Derived
  │     └─ LowerResolution.Injective
  │           └─ LowerResolution.Injective.Derived
  ├─ ReasLib.Algebra.Homology.CochainComplex.KInjective.{Limit,SequentialLimit}
  │     └─ KInjective.DerivedProduct
  ├─ ReasLib.Algebra.Homology.CochainComplex.Filtration.*
  ├─ ReasLib.Algebra.Homology.HomotopyCategory.Bounded
  │     └─ ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded
  ├─ ReasLib.Algebra.Homology.HomotopyCategory.Termwise
  │     ├─ Termwise.BoundedBelow
  │     └─ Termwise.BoundedAbove
  ├─ ReasLib.Algebra.Homology.HomotopyCategory.DegreewiseSplit.NormalForm
  ├─ ReasLib.Algebra.Homology.HomotopyCategory.Injective
  │     ├─ Injective.Mathlib
  │     ├─ Injective.Resolution
  │     ├─ Injective.Functor
  │     └─ Injective.Localization
  ├─ ReasLib.Algebra.Homology.HomotopyCategory.TotalFunctor
  │
  ├─ ReasLib.CategoryTheory.ObjectProperty.Homological
  ├─ ReasLib.CategoryTheory.ShortComplex.ShortExact
  ├─ ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor
  │     ├─ DeltaFunctor.Morphism
  │     ├─ DeltaFunctor.Transport
  │     ├─ DeltaFunctor.Composition.Naturality
  │     └─ DeltaFunctor.Cohomological.Naturality
  ├─ ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence
  │     ├─ Sequence.Augmented
  │     ├─ Sequence.Naturality
  │     └─ Sequence.Functoriality
  ├─ ReasLib.CategoryTheory.DerivedCategory.DeltaFunctor
  ├─ ReasLib.CategoryTheory.DerivedCategory.Bounded
  │     ├─ Bounded.Homology
  │     ├─ Bounded.SingleFunctor.{Comparison,Localization,Computation,Homology}
  │     └─ Bounded.TStructure
  ├─ ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
  │     └─ BoundedLocalization.Computation
  ├─ ReasLib.CategoryTheory.DerivedCategory.Bounded.DeltaFunctor
  ├─ ReasLib.CategoryTheory.DerivedCategory.Homology.Conservative
  ├─ ReasLib.CategoryTheory.InverseSystem.Milnor
  │     └─ ReasLib.CategoryTheory.InverseSystem.Milnor.Transport
  ├─ ReasLib.CategoryTheory.Pro.Sequential
  │     ├─ Sequential.Basic
  │     │     ├─ Sequential.Functoriality
  │     │     └─ Sequential.Realization
  │     │           └─ Sequential.CommonRefinement
  │     │                 └─ CommonRefinement.Functoriality
  │     ├─ Shift
  │     ├─ Isomorphism
  │     ├─ Quotient
  │     │     ├─ Quotient.Functoriality
  │     │     └─ Quotient.NatTrans
  │     ├─ Distinguished
  │     │     ├─ Distinguished.EssentiallyConstant
  │     │     └─ Distinguished.ProZero
  │     └─ DerivedLimit
  │           ├─ DerivedLimit.Limit
  │           ├─ DerivedLimit.Milnor
  │           ├─ DerivedLimit.First
  │           └─ DerivedLimit.Induced.{Limit,First,Isomorphism}
  ├─ ReasLib.CategoryTheory.DerivedCategory.Pro.Sequential
  │     └─ Sequential.Homology
  │           ├─ Homology.Value
  │           └─ Homology.Isomorphism
  ├─ ReasLib.CategoryTheory.DerivedCategory.InjectiveResolution
  ├─ ReasLib.CategoryTheory.Adjunction.Derived.Pointwise
  ├─ ReasLib.CategoryTheory.DerivedCategory.Ext
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Ext.Resolution
  │     └─ ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
  ├─ ReasLib.CategoryTheory.Preadditive.CompactObject
  │     ├─ ReasLib.CategoryTheory.Preadditive.CompactObject.Relative
  │     └─ ReasLib.CategoryTheory.DerivedCategory.Compact (compatibility import)
  ├─ ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit
  │     ├─ Basic
  │     ├─ Presentation
  │     ├─ Homological
  │     └─ Subsequence
  │     │
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.CohomologyInProperty (facade)
  │     │     ├─ CohomologyIn.{Basic,Bounded,Structure,Closure}
  │     │     └─ CohomologyIn.Homology and Homology.{Plus,Minus,Bounded}
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.TruncationTriangle
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.TruncationSplitting
  │     │
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
  │     │     ├─ Preadditive
  │     │     └─ TotalLeftDerived
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
  │     │     ├─ Exact.Composition
  │     │     └─ Exact.Homology
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.FunctorCategory.DerivedEvaluation
  │     │     ├─ DerivedEvaluation.Map
  │     │     ├─ DerivedEvaluation.Functoriality
  │     │     ├─ DerivedEvaluation.Naturality
  │     │     └─ DerivedEvaluation.Diagram
  │     │           └─ Diagram.Computation
  │     ├─ ReasLib.CategoryTheory.Functor.Derived.Exact
  │     │     └─ Exact.Cochain
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded
  │     │     ├─ Bounded.Below.Basic
  │     │     │     ├─ Below.Inclusion
  │     │     │     └─ Below.Composition
  │     │     ├─ Bounded.Above.Basic
  │     │     │     └─ Above.Inclusion
  │     │     ├─ Bounded.TwoSided.Basic
  │     │     │     └─ TwoSided.Inclusion
  │     │     ├─ Bounded.DefinedAt
  │     │     │     ├─ DefinedAt.{Comparison,Instances,Indexing,Value,Denominator,Naturality}
  │     │     │     ├─ DefinedAt.Domain.{Below,Above}
  │     │     │     └─ DefinedAt.Everywhere
  │     │     ├─ Bounded.ComputesAt
  │     │     │     └─ ComputesAt.{Comparison,Instances,Value}
  │     │     └─ Bounded.Homology
  │     │           ├─ Homology.Below
  │     │           └─ Homology.Above
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic
  │     │     ├─ Acyclic.Basic
  │     │     ├─ Acyclic.Comparison
  │     │     ├─ Acyclic.ShortExact
  │     │     ├─ Acyclic.Characterization
  │     │     ├─ Acyclic.Injective
  │     │     ├─ Acyclic.Leray
  │     │     └─ Acyclic.Resolution
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived
  │     │     ├─ RightDerived.Comparison
  │     │     │     └─ Comparison.Naturality
  │     │     ├─ RightDerived.Degree.Naturality
  │     │     ├─ RightDerived.Canonical
  │     │     ├─ RightDerived.Naturality
  │     │     │     ├─ Naturality.Iso
  │     │     │     └─ Naturality.Degree
  │     │     ├─ RightDerived.Cochain
  │     │     │     └─ Cochain.Naturality
  │     │     ├─ RightDerived.DeltaFunctor
  │     │     │     ├─ DeltaFunctor.Connecting
  │     │     │     └─ DeltaFunctor.Sequence
  │     │     │           ├─ Sequence.Augmented
  │     │     │           ├─ Sequence.Naturality
  │     │     │           └─ Sequence.Functoriality
  │     │     ├─ RightDerived.Properties
  │     │     └─ RightDerived.Universality
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived
  │     │     ├─ LeftDerived.Comparison
  │     │     │     └─ Comparison.Naturality
  │     │     ├─ LeftDerived.Degree.Naturality
  │     │     ├─ LeftDerived.HomologicalDegree.Naturality
  │     │     │     └─ HomologicalDegree.Comparison
  │     │     ├─ LeftDerived.Canonical
  │     │     ├─ LeftDerived.Naturality
  │     │     │     ├─ Naturality.Iso
  │     │     │     ├─ Naturality.Degree
  │     │     │     └─ Naturality.HomologicalDegree
  │     │     ├─ LeftDerived.Cochain
  │     │     │     └─ Cochain.Naturality
  │     │     └─ LeftDerived.Properties
  │     ├─ ReasLib.CategoryTheory.Functor.Derived.DefinedAt
  │     │     ├─ DefinedAt.Basic
  │     │     ├─ DefinedAt.Denominator
  │     │     ├─ DefinedAt.Presentation
  │     │     ├─ DefinedAt.Stability
  │     │     ├─ DefinedAt.Domain
  │     │     │     └─ DefinedAt.Triangulated
  │     │     └─ DefinedAt.Biproduct
  │     ├─ ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Denominator
  │     ├─ ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.IdentityDenominator
  │     ├─ ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Triangle
  │     │     ├─ Triangle.Construction
  │     │     ├─ Triangle.Map
  │     │     │     ├─ Triangle.Left
  │     │     │     └─ Triangle.Right
  │     │     └─ Triangle.Distinguished
│     ├─ ReasLib.CategoryTheory.DerivedCategory.Functor.Composition
│     ├─ ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
│     └─ ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
│     ├─ ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
│     └─ ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
│     │
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Limit.BoundedBelow
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Limit.CountableCoproduct
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Limit.Functoriality
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Limit.Products
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Limit.Uniqueness
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Limit.Transport
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Limit.Functor
  │     └─ ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential
  │           ├─ DerivedFunctor
  │           │     ├─ DerivedFunctor.Comparison
  │           │     ├─ DerivedFunctor.Grothendieck
  │           │     └─ DerivedFunctor.Triangulated
  │           ├─ Stage
  │           │     ├─ Stage.Transition
  │           │     ├─ Stage.Functoriality
  │           │     └─ Stage.Naturality
  │           ├─ Tower
  │           │     └─ Tower.Computation
  │           ├─ Pro
  │           │     ├─ Pro.Functoriality
  │           │     └─ Pro.Isomorphism
  │           ├─ Invariant
  │           ├─ Grothendieck
  │           ├─ Resolution
  │           └─ KInjective
  │     └─ ReasLib.CategoryTheory.DerivedCategory.Limit.Tensor
  │           ├─ Tensor.Triangulated
  │           └─ Tensor.Pro
  │
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Truncation.Factorization
  │     ├─ ReasLib.CategoryTheory.DerivedCategory.Truncation.ComposableArrows
  │     └─ ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower
  │           ├─ Tower
  │           ├─ Homology
  │           └─ Comparison
  │
  └─ ReasLib.CategoryTheory.DerivedCategory.Subsequence.Extraction
```

`Pretriangulated/Functor/TriangulatedStructure.lean` is the neutral owner of the Prop-valued
views `Functor.IsTriangulatedWith` and `Functor.HasTriangulatedStructure`.
They expose a noncanonical `CommShift ℤ` without installing a local or global
instance; derived-category leaves use them when exactness is an assertion
rather than a fixed construction.

## Preadditive-Source Functors

`Functor/Induced/Preadditive.lean` owns the functors from a homotopy category
`K(A)` to a derived category `D(C)` that arise from an additive functor out of a
merely preadditive source.  It also owns composite comparisons, including a
comparison against an explicitly isomorphic underived composite, and their
object/morphism computation API.  `Functor/Induced/TotalLeftDerived.lean` adds
the total-left-derived lift when the source itself has a derived category.
The older all-abelian induced-functor layer remains the owner of bounded and
triangulated specializations.

## Deferred Items

- `ResolutionTower.lean` — only 2 downstream imports; low priority

## Key Naming Conventions

| Pattern | Example |
|---------|---------|
| Bounded-below | `.Plus` (matches Mathlib) |
| Bounded-above | `.Minus` |
| Bounded (both) | `.Bounded` |
| Object property | `DerivedCategory.cohomologyIn P` |
| Full subcategory | `DerivedCategory.CohomologyIn P` |
| Bounded full subcategory | `DerivedCategory.{Plus,Minus,Bounded}.CohomologyIn P` |
| Scoped cohomology-in notation | `D[P]`, `D⁺[P]`, `D⁻[P]`, `Dᵇ[P]` |
| Membership and structure | `DerivedCategory.{Plus,Minus,Bounded}.CohomologyIn.{mem_iff,homology_mem,zero_mem,shift_iff}` |
| Coefficient-valued cohomology | `DerivedCategory.{Plus,Minus,Bounded}.CohomologyIn.Homology.{functor,compιIso,shiftSequence,functor.obj_obj,functor.map_hom}`; the unbounded owner has the same suffix, and `FullSubcategory.liftIsHomological` supplies the homological instance |
| Bounded-derived K₀ | `DerivedCategory.Bounded.K0.{fromAbelian,toAbelian,equiv}` |
| Bounded cohomology-in bridge | `DerivedCategory.Bounded.CohomologyIn.{Single,Homology}`, including `Single.functor.{obj_obj,map_hom}` |
| Weak-Serre bounded-derived K₀ | `DerivedCategory.Bounded.CohomologyIn.K0.{fromAbelian,toAbelian,equiv}` |
| Weak-Serre derived comparison | `DerivedCategory.CohomologyIn.Comparison.{functor,compιIso}` with `functor.{obj_obj,map_hom}` computation |
| Bounded-above comparison | `DerivedCategory.Minus.CohomologyIn.Comparison.{Ambient,functor,isEquivalence}` with object/map computation at both lift layers |
| Induced bounded functors | `Functor.{toBoundedBelowDerived,toBoundedAboveDerived,toBoundedDerived}` live in the directional `Functor/Bounded/{Below,Above,TwoSided}/Basic` leaves; each direction has separate `Inclusion`, `Composition`, and `Naturality` leaves |
| Bounded homology | `DerivedCategory.{Plus,Minus,Bounded}.homologyFunctor`; `DerivedCategory/Bounded/Homology` reexports Mathlib's `Plus` owner and supplies the other two directions |
| Termwise bounded homology comparison | `Functor.Homotopy.{Plus,Minus,Bounded}.Homology.{homologyIso,homologyFunctorIso}` in directional `Functor/Bounded/Homology` leaves; sibling `Naturality` leaves expose `cochainNatTrans`, `derivedNatTrans`, and functor-variable naturality |
| Derived Serre quotient | `SerreClassLocalization.Derived.Quotient.{homologyFunctorIso,homologyIso,kernel_eq,isLocalization}`; the functorial owner specializes `Functor.MapDerivedCategory.homologyFunctorIso` |
| Bounded derived Serre quotients | `SerreClassLocalization.Derived.{Plus,Minus,Bounded}.Quotient.{functor,compιIso,kernel_eq,isLocalization}`; `SerreQuotient/Bounded/Computation` supplies `functor.{obj_obj,map_hom}` |
| Sequential termwise colimit | `DerivedCategory.SequentialColimit.{toCone,connecting,presentation,isOf}` |
| Quasi-iso property | `HomotopyCategory.Plus.quasiIso` |
| Derived limit | `DerivedLimit.*`, `HasMilnorTriangle.WithMap`, `IsDerivedLimit`, `IsDerivedLimit.Comparison` |
| Derived-limit functoriality | `HasMilnorTriangle.existsTriangleMorphism`, `HasMilnorTriangle.Morphism.exists_of_hom`, `IsDerivedLimit.existsMap` |
| Tower-isomorphism transport | `SequentialInverseSystem.productIso`, `HasMilnorTriangle.ofTowerIso`, `IsDerivedLimit.ofTowerIso`, `IsDerivedLimit.TowerIso.existsIsoOverStages` |
| Total sequential derived limit | `DerivedLimit.{HasDerivedFunctor,functor,unit,cochainUnit,isRightDerived,cochainIsRightDerived}`; Grothendieck existence is in `Sequential.DerivedFunctor.Grothendieck` |
| Derived stage tower | `DerivedLimit.Stage.{evaluation,derivedEvaluation,unit,transition,cochainTransition,derivedTransition,step,derivedStep,tower,towerFunctor}`; `towerFunctor` specializes the generic `FunctorCategory.DerivedEvaluation.diagramFunctor` |
| Morphism-property preservation | `MorphismProperty.{IsMappedBy,IsPreservedBy}`; general composition has an explicit intermediate property, while same-property endofunctor composition is inferred |
| Sequential pro-morphism representatives | `Pro.SequentialHom.{refine,id,comp}` in `Sequential.Basic`, `toHom` in `Sequential.Realization`, and `{Equivalent,Quotient,quotientToHom}` in `Sequential.CommonRefinement` |
| Sequential pro-morphism classes | `Pro.SequentialHom.Quotient.{id,comp,map,ofNatTrans}`; `quotientToHom_ofNatTrans` computes the comparison as `Pro.lim.map` |
| Derived limits of sequential pro-classes | `Pro.SequentialHom.Quotient.{limitMap,firstDerivedLimitMap,maps_isIso}`; representative computations use the corresponding `_mk` lemmas |
| Distinguished sequential systems | `Pro.Sequential.Distinguished.EssentiallyConstant.{existsStageRepresentative,existsValueTriangle,middle}` and `Pro.Sequential.Distinguished.ProZero.{toHom_isIso,quotientToHom_isIso,hasRepresentativeInverse}` |
| Bounded derived sequential systems | `DerivedCategory.Pro.Sequential.Homology.{existsValue,essentiallyConstant,hasValueZero,toHom_isIso,toHom_isIso_iff}`; quotient and representative-inverse companions live beside the canonical `SequentialHom.ofNatTrans` realization in `Homology.Isomorphism` |
| Stagewise pro-isomorphisms | `DerivedLimit.Pro.{realization,isomorphisms,representative,mem_isomorphisms_iff,Invariant,map_isIso}`; `isomorphisms` is the inverse image of categorical isomorphisms under `realization`, and the standard invariant model is in `Sequential.Grothendieck` |
| Tensor-derived-limit composites | `DerivedLimit.{tensorRightFactor,tensor,tensorLeftFactor,tensorLeft}`; shift/triangle laws are in `Limit.Tensor.Triangulated`, and pro-invariance is in `Limit.Tensor.Pro` |
| Stage-tower realization | `DerivedLimit.Stage.TowerFunctor.essSurj_of_resolution`; enough-injectives specialization in `Sequential.KInjective` |
| Lower derived-truncation tower | `DerivedCategory.Truncation.Lower.{tower,toStage,Comparison}`, `Comparison.Exists` |
| Exact discrete derived coproduct | `DerivedCategory.Coproduct.q_preservesCoproduct_of_exact`, `cofanIsColimit_of_termwise` |
| Countable derived coproducts | `DerivedCategory.Coproduct.hasCountableCoproducts_of_countableAB4` |
| Derived products | `DerivedCategory.Product.q_preservesProduct_of_exact`, `modelFan`, `modelFanIsLimit`, `homologyProductComparison`, `homologyProductComparison_π`, `homologyProductComparison_isIso_of_exact`; K-injective specialization: `CochainComplex/KInjective/DerivedProduct` |
| Homotopy colimit | `Pretriangulated/HomotopyColimit/{Basic,Presentation,Homological,Subsequence}`; `HomotopyColimit.{IsOf,Presentation}` |
| Total left derived functor | `Functor.LeftDerived.Homotopy.{functor,counit}` |
| Exact-functor objectwise comparisons | `Functor.MapDerivedCategory.objIso`, `ExactFunctor.MapDerivedCategory.compObjIso` |
| Preadditive-source induced functor | `Functor.Homotopy.toDerived` |
| Preadditive-source composite | `Functor.Homotopy.Comp.toDerived` |
| Composite with an underived comparison iso | `Functor.Homotopy.Comp.isoOfIso` |
| Total left-derived composite | `Functor.Homotopy.LeftDerived.total` |
| Bounded homotopy maps | `Functor.Homotopy.{Plus,Minus,Bounded}`, with map, inclusion, quotient, computation, composition, shift, exactness, and 2-cell APIs; `Bounded/Functor/Naturality` records naturality of the cochain-to-homotopy quotient comparison |
| Cochain-level total right derived functor | `Functor.RightDerived.Cochain.{toDerived,functor,unit,isRightDerived}`; Grothendieck sources infer `.hasDerived` globally |
| Cochain-level exact-functor derivation | `Functor.RightDerived.Exact.Cochain.isRightDerived`, using `mapDerivedCategoryFactors.inv` and homological-complex quasi-isomorphisms |
| K-injective total right derived functor | `Functor.RightDerived.KInjective.{functor,unit,isRightDerived}` |
| Homotopy/cochain comparison | `Functor.RightDerived.Homotopy.{toDerived,cochainIso}` |
| Derived functor-category evaluation | `FunctorCategory.DerivedEvaluation.{functor,cochainFunctor,unit,cochainMap,derivedMap,familyFunctor,diagramFunctor}` over Mathlib's `CategoryTheory.evaluation` and `Functor.flip`, with minimal-assumption laws in `DerivedEvaluation.{Functoriality,Naturality}` |
| Derived stage evaluation | thin `ℕᵒᵖ` specializations `DerivedLimit.Stage.{derivedEvaluation,cochainEvaluation,unit,derivedTransition,derivedStep}` with index-order laws in `Stage.Functoriality` and unit squares in `Stage.Naturality` |
| Derived-functor composition | unconditional `Functor.LeftDerived.Homotopy.Composition.{counit,comparison,comparison_fac}`; conditional `.iso` under comparison invertibility |
| Bounded induced functor | `Functor.toBoundedBelowDerived`, `Functor.toBoundedAboveDerived`, `Functor.toBoundedDerived` |
| Canonical bounded single objects | `DerivedCategory.{Plus,Minus,Bounded}.singleFunctor C n` |
| Localization models of bounded single objects | `DerivedCategory.{Plus,Minus,Bounded}.singleFunctor.fromHomotopy C n`, with `.compInclusionIso` and `.iso` |
| Bounded single-object computation | `DerivedCategory.{Plus,Minus,Bounded}.singleFunctor.compHomologyIso C n` |
| Bounded induced single-object comparison | `Functor.toBoundedBelowDerived.singleIso`, `Functor.toBoundedAboveDerived.singleIso`, `Functor.toBoundedDerived.singleIso` |
| Bounded t-structures and conservativity | `DerivedCategory.{Minus,Bounded}.{TStructure.t,IsGE,IsLE,isIso_iff}` |
| Canonical derived delta functor | `DerivedCategory.Delta.functor` |
| Bounded-below localization delta functor | `DerivedCategory.Plus.Delta.functor` |
| Bounded-below localization comparison | `DerivedCategory.Plus.Qh.compInclusionIso` |
| Bounded-below right derived functor | `Functor.RightDerived.{degree,zero}` and `Functor.RightDerived.degree.{map,mapIso}` for arbitrary chosen models |
| Canonical bounded-below right derived functor | `Functor.RightDerived.Bounded.{functor,unit,degree,zero,map,mapIso,zero_naturality}`; `Bounded.degree.{map,mapIso}`; `fromCochainMap` and its source-, argument-, and functor-naturality API |
| Bounded-above left derived functor | `Functor.LeftDerived.{degree,homologicalDegree,zero}` with `{degree,homologicalDegree}.{map,mapIso}` for arbitrary chosen models |
| Canonical bounded-above left derived functor | `Functor.LeftDerived.Bounded.{functor,counit,degree,homologicalDegree,zero,map,mapIso,zero_naturality}`; `Bounded.{degree,homologicalDegree}.{map,mapIso}`; the dual `fromCochainMap` and its argument-, target-, and functor-naturality API |
| Derived cohomology conservativity | `DerivedCategory.isIso_iff_homology_map_isIso` |
| T-structure shifted-Hom gap | `TStructure.shiftedHom_subsingleton_of_isLE_of_isGE` |
| Boundary shifted-Hom comparison | `DerivedCategory.ShiftedHom.Boundary.toHomology`, `toHomology_bijective` |
| Single-degree shifted Hom | `DerivedCategory.Single.ShiftedHom.zeroEquiv` |
| Bounded-below right-derived degree-zero properties | `Functor.RightDerived.degree.isZero_of_neg`, `Functor.RightDerived.zero.preservesFiniteLimits`, `Functor.RightDerived.zero.isIso_iff_preservesFiniteLimits` |
| Bounded-above left-derived degree-zero properties | `Functor.LeftDerived.degree.isZero_of_pos`, `Functor.LeftDerived.zero.preservesFiniteColimits`, `Functor.LeftDerived.zero.isIso_iff_preservesFiniteColimits` |
| Positive right-derived vanishing | `Functor.RightDerived.Bounded.Vanishes.aboveZero`, `Functor.RightDerived.Vanishes.aboveZero` |
| Right-acyclicity criteria | `Functor.RightAcyclic.Bounded.{iff_zero_and_vanishes,iff_vanishes}`, `Functor.RightAcyclic.{iff_zero_and_vanishes,iff_vanishes}` |
| Bounded-below right-derived δ-functor | `Functor.RightDerived.{delta,cohomological}` and `Functor.RightDerived.Universal.{ofAcyclic,ofComparison}` |
| Derived-functor composition comparison | `Functor.RightDerived.Composition.comparison`, `Functor.LeftDerived.Composition.comparison`; arbitrary models and standard `D⁺` specialize under `.Localization` and `.BoundedBelow` |
| Bounded-below right-acyclic short exactness | `Functor.RightAcyclic.Bounded.middle_of_shortExact` |
| Bounded/unbounded source-definedness | `Functor.RightDerived.DefinedAt.{iff_boundedBelow,boundedBelow,ofBoundedBelow}` and the bounded-above left-derived analogues; objectwise value, denominator, common-domain, and global natural-isomorphism APIs live under `Functor.{RightDerived,LeftDerived}.Value` |
| Bounded/unbounded pointwise computation | `Functor.RightDerived.ComputesAt.{iff_boundedBelow,boundedBelow,ofBoundedBelow}` and the bounded-above left-derived analogues; this is the stronger identity-denominator layer, not weak pointwise Kan-extension existence |
| K-injective bounded pointwise computation | `Functor.KInjective.Bounded.computesRightDerivedAt` |
| Bounded-below K-injective globalization | `Functor.KInjective.Bounded.{computesAt,computesAtOfInjectivePlus,everywhereDefinedOfResolutions,definedAtOfResolutions,hasPointwiseOfResolutions,everywhereDefinedOfEnoughInjectives}`; under enough injectives, global source-definedness is the canonical owner and its objectwise consequence is inferred |
| Bounded-above K-projective globalization | `Functor.KProjective.Bounded.{computesAt,computesAtOfProjectiveMinus,everywhereDefinedOfResolutions,definedAtOfResolutions,hasPointwiseOfResolutions,everywhereDefinedOfEnoughProjectives}` with the dual canonical-owner hierarchy |
| K-injective global right-derived existence | `Functor.KInjective.hasRightDerivedFunctor_of_nonempty_resolutions` |
| Source-defined derived values | `Functor.{RightDerived,LeftDerived}.DefinedAt` and `.EverywhereDefined` from `DefinedAt.Basic`; ordinary-denominator criteria and canonical (co)limit instances from `DefinedAt.Denominator`; selected cone/cocone data from `DefinedAt.Presentation`; denominator and isomorphism transport from `DefinedAt.Stability` |
| Essential-constancy derived domain | `Functor.RightDerived.DefinedAt.objects`, `Functor.LeftDerived.DefinedAt.objects` |
| Source-defined two-out-of-three | `Functor.RightDerived.DefinedAt.Triangle.obj₃`, `Functor.LeftDerived.DefinedAt.Triangle.obj₃`, and their first/second-vertex companions |
| Computing-value two-out-of-three | `Functor.computesRightDerivedAt_obj₁/obj₂/obj₃_of_distinguished_triangle` and the left-derived companions |
| Canonical pointwise-value triangles | `rightDerivedValueTriangle`, `leftDerivedValueTriangle`; component computation from `Triangle.Construction`; `rightDerivedValueTriangleMap`, `leftDerivedValueTriangleMap` and the `Functor.RightDerived.Pointwise.ValueTriangle.functor`/`Functor.LeftDerived.Pointwise.ValueTriangle.functor` packaging from `Triangle.Map`; distinguishedness from `Triangle.Distinguished` |
| Pointwise derived adjunction | `Adjunction.pointwiseDerivedHomEquiv`, `PointwiseDerivedHomEquiv.IsCanonical` |
| Acyclic computation | bounded/unbounded objectwise and termwise `_iff` from `Acyclic.Comparison`; `RightAcyclic.Bounded.Termwise.computesRightDerivedAt` and its bounded-above left dual; injective specializations `Functor.RightAcyclic.Bounded.of_injective`, `Functor.RightAcyclic.of_injective` |

## Notation Registry (all scoped in CategoryTheory)

| Notation | Expansion | Defined in |
|----------|-----------|------------|
| `D(A)` | `DerivedCategory A` | `Bounded.lean` |
| `H⁽i⁾` | `DerivedCategory.homologyFunctor _ i` | `Bounded.lean` |
| `D⁻(A)` | `DerivedCategory.Minus A` | `Bounded.lean` |
| `Dᵇ(A)` | `DerivedCategory.Bounded A` | `Bounded.lean` |
| `K⁻(A)` | `HomotopyCategory.Minus A` | `HomotopyCategory/Bounded.lean` |
| `Kᵇ(A)` | `HomotopyCategory.Bounded A` | `HomotopyCategory/Bounded.lean` |
| `Comp⁻(A)` | `CochainComplex.Minus A` | `CochainComplex/Bounded.lean` |
| `Compᵇ(A)` | `CochainComplex.Bounded A` | `CochainComplex/Bounded.lean` |
| `Ext⁽n⁾(X, Y)` | `ShiftedHom X Y n` | `Ext.lean` |
| `Qis⁺(A)` | `HomotopyCategory.Plus.quasiIso A` | Mathlib / `HomotopyCategory/QuasiIso/Bounded.lean` |
| `Qis⁻(A)` | `HomotopyCategory.Minus.quasiIso A` | `HomotopyCategory/QuasiIso/Bounded.lean` |
| `Qisᵇ(A)` | `HomotopyCategory.Bounded.quasiIso A` | `HomotopyCategory/QuasiIso/Bounded.lean` |
| `Ac⁺(A)` | `HomotopyCategory.Plus.acyclic A` | `HomotopyCategory/QuasiIso/Bounded.lean` |
| `Ac⁻(A)` | `HomotopyCategory.Minus.acyclic A` | `HomotopyCategory/QuasiIso/Bounded.lean` |
| `Acᵇ(A)` | `HomotopyCategory.Bounded.acyclic A` | `HomotopyCategory/QuasiIso/Bounded.lean` |
| `K⁺ᵢ(A)` | `HomotopyCategory.Plus.Injective A` | `HomotopyCategory/Injective.lean` |
| `compactObjectSubcategory D` | compact full subcategory | `Preadditive/CompactObject.lean` |
| `IsCompactObjectOn P K` | compactness on ambient coproducts whose apex satisfies `P` | `Preadditive/CompactObject/Relative.lean` |
