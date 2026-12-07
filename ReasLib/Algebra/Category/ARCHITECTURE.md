# Algebraic Category Infrastructure

This subtree contains reusable categories and enrichments whose primary mathematical owner is
algebra, rather than a particular Stacks Project chapter.

| Area | Leaf import | Main downstream surface |
|------|-------------|-------------------------|
| DG enrichment core | `DifferentialGraded/Basic` | `DifferentialGradedCategory`, `X ⟶[n] Y`, differential and signed-composition computation API |
| All degree-zero morphisms | `DifferentialGraded/DegreeZero` | `DegreeZero` with canonical `Preadditive` and `Linear R` instances |
| Closed degree-zero morphisms | `DifferentialGraded/Closed` | `Comp`, `CompHom`, `Comp.forgetToDegreeZero`, and preadditive/linear computation API |
| DG homotopy category | `DifferentialGraded/Homotopy` | `K`, `Homotopic`, module-valued `HomotopyClass`, representatives, and the full/essentially-surjective quotient functor |
| Additive DG homotopy category | `DifferentialGraded/Homotopy/Preadditive` | canonical `Preadditive`/`Linear R` instances on `K` and additive/linear quotient-functor API |
| DG functor data | `DifferentialGraded/Functor/Basic` | `DgFunctor`, `mapLinear`, additive computation API |
| DG functor composition | `DifferentialGraded/Functor/Composition` | strict `DgFunctor.id`, `DgFunctor.comp`, and object/morphism/linearity computation API |
| DG functor on `Comp` and `K` | `DifferentialGraded/Functor/Homotopy` | `mapCompHom`, `mapComp`, `mapK`, representative/quotient computations, and additive/linear functor instances |
| Composition on induced DG functors | `DifferentialGraded/Functor/CompositionHomotopy` | identity/composition computations for `mapCompHom`, `mapComp`, `mapHomotopyClass`, and `mapK` |
| Differential graded direct sums | `DifferentialGraded/DirectSum` | `IsDifferentialGradedDirectSum`, explicit `BinaryBicone`, `lift`/`desc`, and binary-biproduct universal-property API |
| Lie algebras | `LieAlgebraCat/Basic` | `LieAlgebraCat` and its forgetful functor to `ModuleCat` |
| Modules underlying commutative algebras | `CommRingCat/Under/Module` | `CommRingCat.Under.forgetToModule` with object, morphism, and underlying-carrier compatibility API |
| Free commutative algebras under a ring | `CommRingCat/Under/FreeAlgebra` | resolution-independent `FreeAlgebra.{functor,carrier,adjunction,generator,map,polynomialFunctor,polynomialNatIso}` API with symmetric generator and naturality formulas; `generator.iterate` is the thin specialization of the category-generic `Adjunction.unit.iterateApp` |
| Polynomial-algebra simplicial resolutions | `CommRingCat/PolynomialResolution/{Construction,Generators,Contraction/{UnderlyingSet,FreeResolution},AlternatingFace}`; aggregate `CommRingCat/PolynomialResolution` | construction and generator formulas are independent of the two contraction endpoints and alternating-face consequences; `underlying.module.hom_mem` exposes the module-view bridge, while resolution-independent generator iteration remains uniquely owned by `Under/FreeAlgebra` |
| Free-module simplicial resolutions | `ModuleCat/FreeForgetResolution/{Construction,Generators,Generators/FiniteSums,Contraction,AlternatingFace}`; aggregate `ModuleCat/FreeForgetResolution` | `freeMk.{iterate,iterateNat}` and low-degree formulas form the base generator API; dependent finite-sum formulas, the underlying-set contraction, and alternating-face quasi-isomorphisms are independently importable leaves over `Adjunction.unit.iterateApp` |
| Filtered commutative-ring representatives | `CommRingCat/FilteredColimit/Representatives`; aggregate `CommRingCat/FilteredColimit` | `CommRingCat.FilteredColimits.{nontrivial_of_isColimit,nontrivial_of_all,exists_rep,rep_eq_iff_exists,exists_rep_finite,exists_rep_eq_finite}` specializes the generic concrete-colimit API to Mathlib's explicit mixed-universe colimit cocone, so ring applications need not expose forgetful-functor preservation plumbing |
| Filtered commutative-algebra descent | `CommAlgCat/FilteredColimit/{Preserves,Representatives,FinitelyGenerated}`; aggregate `CommAlgCat/FilteredColimit` | `CommAlgCat.FilteredColimits` registers forgetful preservation under the honest `[UnivLE]` universe boundary and exposes single/finite representative APIs; the separate finitely-generated leaf owns subalgebra factorization and injective-stage descent |
| Matrix Morita theory | `ModuleCat/Matrix` | `ModuleCat.matrixRightEquivalence` for right modules over full matrix rings |
| Module subobjects | `ModuleCat/Subobject` | the canonical submodule/subobject transport and the subtype-monomorphism bridge |
| Module flatness comparison | `ModuleCat/Flat` | `ModuleCat.moduleFlat_{of_iso,iff_of_iso}` transports the algebraic `Module.Flat` predicate across explicit `ModuleCat` isomorphisms |
| Restriction-of-scalars injectives | `ModuleCat/ChangeOfRings/{Injective,Counterexample}` | flatness criteria for preservation of injectives and the `ℤ → ZMod p` counterexample |
| Module-category zero functor | `ModuleCat/ZeroFunctor` | the nonzero regular `ZMod 2`-module witness used with `Functor/Zero` |
| Filtered module representatives | `ModuleCat/FilteredColimit/Mono` | `ModuleCat.FilteredColimits.{exists_ι_preimage,exists_ι_preimage_finite,rep_eq_iff_exists,exists_rep_eq_finite}` hides forgetful-functor preservation and supplies single or finite common-stage representatives; `ι_mono_of_map_mono` is the monomorphic-diagram specialization |
| Module universe lifting | `ModuleCat/Ulift/Colimits` | `ModuleCat.uliftFunctor.preservesColimitsOfSize` and `ModuleCat.uliftFunctor.forget₂Iso` expose arbitrary-size colimit preservation and the natural comparison with the additive-group lift, including both component formulas |
| Module-presheaf slice restriction | `ModuleCat/Presheaf/{Over,OverSections}` | for an arbitrary `RingCat`-valued presheaf: slice restriction functor `overFunctor`, object- and morphism-level restriction `M.over U`, and terminal-evaluation/reconstruction/naturality APIs backed by `Functor/SectionsTerminal` |
| Commutative-ring module presheaves | `ModuleCat/Presheaf/{CommRing,Flat,Sheafification,SheafificationAdjunction,SheafificationMonoidal,CommRingSheafificationMonoidal}` | `ringPresheaf`, `PresheafOfModules.IsFlat`, flat ring maps, commutative-ring module sheafification, its adjunction/computation API, and explicit-monoidal tensor comparisons |
| Module-sheaf slice sections | `ModuleCat/Sheaf/OverSections` | for an arbitrary `RingCat`-valued ring sheaf: terminal evaluation of sections on a slice, inverse restriction formulas, and map naturality |
| Module sheaves on ringed sites | `ModuleCat/Sheaf/RingedSite/{Flat,Sections,Sheafification,SheafificationAdjunction,SheafificationMonoidal,Tensor}` | ordinary section restriction and its naturality/composition, tensor-exact flatness, fixed-ring module sheafification, its adjunction API, explicit-monoidal comparisons, and source-facing tensor/map/functor API; slice-site assumptions use Mathlib's standard families directly |
| Filtered differential modules | `ModuleCat/Filtration/DifferentialObject` | canonical filtered-object and one-object homological-complex realizations of filtered square-zero linear maps, with convergence bridges |
| Filtered module cohomology | `ModuleCat/Filtration/Cohomology` | explicit quotient-stage, submodule, and graded-piece models for induced cohomology filtrations |
| Filtered module limitation | `ModuleCat/Filtration/Counterexample` | the non-abelianity of the category of filtered modules over a nontrivial ring |

`ModuleCat/Flat.lean` keeps `Module.Flat` as the algebraic owner and adds only the categorical
comparison surface `ModuleCat.moduleFlat_of_iso` and `ModuleCat.moduleFlat_iff_of_iso`.  The
isomorphism is explicit comparison data; these declarations are intentionally not instances.
Registering the forward bridge globally would ask typeclass search to guess a chosen comparison
isomorphism and would make the categorical/algebraic boundary an ambient search side effect.
Downstream stalk, tensor, and pullback arguments can therefore transport flatness by a short named
theorem without rebuilding a local instance or introducing a competing flatness predicate.
The apparent opportunity to weaken the adapter to `[Ring R]` was checked and rejected: the
`ModuleCat` carrier requires a ring while Mathlib's `Module.Flat` requires a commutative semiring,
so `[CommRing R]` is the genuine common boundary.  A semimodule version would be a separate owner,
not a weaker signature here.
The local proof-unit manifest and parameter-choice rationale are recorded in
[`ModuleCat/PROOF_DEBT.md`](ModuleCat/PROOF_DEBT.md).

## Layering

`DifferentialGraded/Basic.lean` owns only the enrichment-level structure: integer-graded hom
modules, the differential, units, signed composition, and transport/computation lemmas.  It does
not import `stacks_project`.

The narrow DG dependency graph is:

```text
Basic ─> DegreeZero ─> Closed ─┬─> Homotopy ─> Homotopy/Preadditive ─┐
                               └─> DirectSum                         │
Basic ─> Functor/Basic ───────────────────────────────────────────────┴─> Functor/Homotopy ─┐
                        └─> Functor/Composition ────────────────────────────────────────────┴─> Functor/CompositionHomotopy
```

Import the lowest layer that expresses the use site.  For example, an ordinary construction on
all degree-zero morphisms should import `DegreeZero`; a functor that only maps homogeneous
morphisms should import `Functor/Basic`; a construction that composes DG functors should import
`Functor/Composition`; code needing only quotient representatives should import `Homotopy`; code
using sums, scalar multiples, additive functors, or `R`-linear functors on `K` should import
`Homotopy/Preadditive`; and code using a DG functor on `Comp` or `K` should import
`Functor/Homotopy`.  Code that needs identity or composition formulas after passing to `Comp` or
`K` should import `Functor/CompositionHomotopy`.

`DifferentialGraded/DirectSum.lean` depends on `DifferentialGraded/Closed.lean` and owns split
binary direct-sum data in `Comp R A`, where degree-zero closedness is carried by the morphism
types.  Import this leaf when a downstream construction needs the supplied bicone or its local
binary-biproduct witness.  Its `lift`, `desc`, `eq_lift`, and `eq_desc` API works directly with
the supplied structure maps, so a caller need not first package a `BinaryFan` or `BinaryCofan`.
It intentionally does not install global biproduct choices for an entire differential graded
category.
