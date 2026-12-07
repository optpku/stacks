module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RelativeDualizing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RelativeDualizing.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Family
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.StalkFlatness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Square
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme.LeftDerived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction

/-! # Relative dualizing complexes of Cohen–Macaulay families of curves -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeDualizingComplex

variable {S : Scheme.{u}}

/-! The source specializations below use the native small-étale theory of
pseudo-coherence and relative Tor dimension. Scheme charts are computed by
`schemeChart` and compared through `qcohSchemeChart_isEpsilonStarPullback`.
No left-derived direct-image or auxiliary ringed-space tensor availability is
needed to state these conclusions. The later conditional APIs retain their
existing signatures for callers. -/

/-- The relative dualizing complex defines a quasi-coherent object on every
scheme chart by intrinsic étale inverse image and right-derived direct image. -/
def schemeChartComplex {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [Proper f] [Flat f] [FinitePresentation f] (C : RelativeDualizingComplex f)
    (U : smallEtaleSite X) : Scheme.DerivedQCoh U.left.left :=
  qcohSchemeChart U ⟨C.complex,
    PseudoCoherent.derivedQuasiCoherentModuleProperty C.isPerfect.1⟩

/-- The relative dualizing chart retains the actual intrinsic étale
comparison maps supplied by the canonical restriction adjunction. -/
def schemeChartComplexComparison {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [Proper f] [Flat f] [FinitePresentation f] (C : RelativeDualizingComplex f)
    (U : smallEtaleSite X) :
    ((AlgebraicSpace.DerivedQCoh.schemeToSpaceDerived U.left).obj
      (schemeChartComplex f C U)).obj ⟶
        (ModuleDerived.pullback U.hom).obj C.complex :=
  qcohSchemeChartComparison U ⟨C.complex,
    PseudoCoherent.derivedQuasiCoherentModuleProperty C.isPerfect.1⟩

/-- The scheme chart realization of a relative dualizing complex agrees with
its intrinsic étale restriction under the canonical `ε*` comparison. -/
theorem schemeChartComplex_comparison {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [Proper f] [Flat f] [FinitePresentation f] (C : RelativeDualizingComplex f)
    (U : smallEtaleSite X) :
    isEpsilonStarPullback U.left ((ModuleDerived.pullback U.hom).obj C.complex)
      (schemeChartComplex f C U) :=
  qcohSchemeChart_isEpsilonStarPullback U ⟨C.complex,
    PseudoCoherent.derivedQuasiCoherentModuleProperty C.isPerfect.1⟩

/-- On quasi-coherent cohomology, the right-derived chart operation computes
ordinary restriction of the cohomology sheaf. In particular, the degree `-1`
sheaf used in 0E6P is the same sheaf on the scheme chart. -/
theorem schemeChartComplex_cohomology {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [Proper f] [Flat f] [FinitePresentation f] (C : RelativeDualizingComplex f)
    (U : smallEtaleSite X) (n : ℤ) :
    IsIsomorphic
      (RingedSpace.ModuleDerived.cohomologySheaf (schemeChartComplex f C U).obj n)
      ((Modules.restrictToScheme U.left).obj
        ((Modules.pullback U.hom).obj (cohomologySheaf C.complex n))) :=
  sorry

/-- The relative dualizing complex of a Cohen–Macaulay family of curves of
relative dimension 1 is the shift by `1` of its degree `-1` cohomology sheaf. -/
theorem isIsomorphic_cohomologySheaf_shift_of_isFamily {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    IsIsomorphic C.complex
      (((DerivedCategory.singleFunctor (Modules X) 0).obj
          (cohomologySheaf C.complex (-1)))⟦(1 : ℤ)⟧) :=
  sorry

/-- The relative dualizing complex of a Cohen–Macaulay family of curves of
relative dimension 1 is bounded above by degree `-1`. -/
theorem isLE_negOne_of_isFamily {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    C.complex.IsLE (-1) :=
  by
    obtain ⟨e⟩ := isIsomorphic_cohomologySheaf_shift_of_isFamily f C
    let M := (DerivedCategory.singleFunctor (Modules X) 0).obj
      (cohomologySheaf C.complex (-1))
    letI : (M⟦(1 : ℤ)⟧).IsLE (-1) :=
      DerivedCategory.TStructure.t.isLE_shift M 0 1 (-1)
    exact DerivedCategory.TStructure.t.isLE_of_iso e.symm (-1)

/-- The relative dualizing complex of a Cohen–Macaulay family of curves of
relative dimension 1 is bounded below by degree `-1`. -/
theorem isGE_negOne_of_isFamily {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    C.complex.IsGE (-1) :=
  by
    obtain ⟨e⟩ := isIsomorphic_cohomologySheaf_shift_of_isFamily f C
    let M := (DerivedCategory.singleFunctor (Modules X) 0).obj
      (cohomologySheaf C.complex (-1))
    letI : (M⟦(1 : ℤ)⟧).IsGE (-1) :=
      DerivedCategory.TStructure.t.isGE_shift M 0 1 (-1)
    exact DerivedCategory.TStructure.t.isGE_of_iso e.symm (-1)

/-- The degree `-1` cohomology sheaf of the relative dualizing complex of a
Cohen–Macaulay family of curves of relative dimension 1, viewed in degree `0`,
is a pseudo-coherent derived `𝒪_X`-module. -/
theorem cohomologySheaf_isPseudoCoherent_of_isFamily {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    IsPseudoCoherent X
      ((DerivedCategory.singleFunctor (Modules X) 0).obj
        (cohomologySheaf C.complex (-1))) :=
  sorry

/-- The degree `-1` cohomology sheaf of the relative dualizing complex of a
Cohen–Macaulay family of curves of relative dimension 1 is flat over the base. -/
theorem cohomologySheaf_flatOver_of_isFamily {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    ∀ sq : EtaleSquare f,
      Scheme.Modules.IsStalkFlatOver
        ((Modules.restrictToScheme sq.left.left).obj
          ((Modules.pullback sq.left.hom).obj (cohomologySheaf C.complex (-1))))
        sq.map.left :=
  sorry

/-- Formation of the degree `-1` cohomology sheaf of the relative dualizing
complex of a Cohen–Macaulay family of curves of relative dimension 1 commutes
with arbitrary base change. -/
theorem cohomologySheaf_baseChange_of_isFamily {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) {X' Y' : AlgebraicSpace S}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y)
    (sq : IsPullback g' f' f g)
    (C' : @RelativeDualizingComplex S X' Y' f'
      (Proper.of_isPullback sq inferInstance) (Flat.of_isPullback sq inferInstance)
      (FinitePresentation.of_isPullback sq inferInstance)) :
    IsIsomorphic
      ((Modules.pullback g').obj (cohomologySheaf C.complex (-1)))
      (cohomologySheaf (@C'.complex) (-1)) :=
  sorry

/-- The relative dualizing complex of a Cohen–Macaulay family of curves of
relative dimension 1 is bounded above by degree `-1`. -/
theorem isLE_negOne {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [∀ sq : EtaleSquare f,
      (Functor.Homotopy.toDerived (Modules.restrictToScheme sq.left.left)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (Modules (ofOver sq.left.left)) (ComplexShape.up ℤ))]
    [∀ sq : EtaleSquare f,
      ∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).carrier,
      DerivedCategory.DerivedTensor.Right.Has
        (C := RingedSpace.Modules
          ((RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).restrict U.isOpenEmbedding))] [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    C.complex.IsLE (-1) :=
  isLE_negOne_of_isFamily f C

/-- The relative dualizing complex of a Cohen–Macaulay family of curves of
relative dimension 1 is bounded below by degree `-1`. -/
theorem isGE_negOne {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [∀ sq : EtaleSquare f,
      (Functor.Homotopy.toDerived (Modules.restrictToScheme sq.left.left)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (Modules (ofOver sq.left.left)) (ComplexShape.up ℤ))]
    [∀ sq : EtaleSquare f,
      ∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).carrier,
      DerivedCategory.DerivedTensor.Right.Has
        (C := RingedSpace.Modules
          ((RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).restrict U.isOpenEmbedding))] [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    C.complex.IsGE (-1) :=
  isGE_negOne_of_isFamily f C

/-- The relative dualizing complex of a Cohen–Macaulay family of curves of
relative dimension 1 is the shift by `1` of its degree `-1` cohomology sheaf. -/
theorem isIsomorphic_cohomologySheaf_shift {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [∀ sq : EtaleSquare f,
      (Functor.Homotopy.toDerived (Modules.restrictToScheme sq.left.left)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (Modules (ofOver sq.left.left)) (ComplexShape.up ℤ))]
    [∀ sq : EtaleSquare f,
      ∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).carrier,
      DerivedCategory.DerivedTensor.Right.Has
        (C := RingedSpace.Modules
          ((RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).restrict U.isOpenEmbedding))] [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    IsIsomorphic C.complex
      (((DerivedCategory.singleFunctor (Modules X) 0).obj
          (cohomologySheaf C.complex (-1)))⟦(1 : ℤ)⟧) :=
  isIsomorphic_cohomologySheaf_shift_of_isFamily f C

/-- The degree `-1` cohomology sheaf of the relative dualizing complex of a
Cohen–Macaulay family of curves of relative dimension 1, viewed in degree `0`,
is a pseudo-coherent derived `𝒪_X`-module. -/
theorem cohomologySheaf_isPseudoCoherent {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [∀ sq : EtaleSquare f,
      (Functor.Homotopy.toDerived (Modules.restrictToScheme sq.left.left)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (Modules (ofOver sq.left.left)) (ComplexShape.up ℤ))]
    [∀ sq : EtaleSquare f,
      ∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).carrier,
      DerivedCategory.DerivedTensor.Right.Has
        (C := RingedSpace.Modules
          ((RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).restrict U.isOpenEmbedding))] [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    IsPseudoCoherent X
      ((DerivedCategory.singleFunctor (Modules X) 0).obj
        (cohomologySheaf C.complex (-1))) :=
  cohomologySheaf_isPseudoCoherent_of_isFamily f C

/-- The degree `-1` cohomology sheaf of the relative dualizing complex of a
Cohen–Macaulay family of curves of relative dimension 1 is flat over the base. -/
theorem cohomologySheaf_flatOver {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [∀ sq : EtaleSquare f,
      (Functor.Homotopy.toDerived (Modules.restrictToScheme sq.left.left)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (Modules (ofOver sq.left.left)) (ComplexShape.up ℤ))]
    [∀ sq : EtaleSquare f,
      ∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).carrier,
      DerivedCategory.DerivedTensor.Right.Has
        (C := RingedSpace.Modules
          ((RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).restrict U.isOpenEmbedding))] [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) :
    ∀ sq : EtaleSquare f,
      Scheme.Modules.IsStalkFlatOver
        ((Modules.restrictToScheme sq.left.left).obj
          ((Modules.pullback sq.left.hom).obj (cohomologySheaf C.complex (-1))))
        sq.map.left :=
  cohomologySheaf_flatOver_of_isFamily f C

/-- Formation of the degree `-1` cohomology sheaf of the relative dualizing
complex of a Cohen–Macaulay family of curves of relative dimension 1 commutes
with arbitrary base change. -/
theorem cohomologySheaf_baseChange {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [∀ sq : EtaleSquare f,
      (Functor.Homotopy.toDerived (Modules.restrictToScheme sq.left.left)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (Modules (ofOver sq.left.left)) (ComplexShape.up ℤ))]
    [∀ sq : EtaleSquare f,
      ∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).carrier,
      DerivedCategory.DerivedTensor.Right.Has
        (C := RingedSpace.Modules
          ((RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).restrict U.isOpenEmbedding))] [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) {X' Y' : AlgebraicSpace S}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [∀ sq : EtaleSquare f',
      (Functor.Homotopy.toDerived (Modules.restrictToScheme sq.left.left)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (Modules (ofOver sq.left.left)) (ComplexShape.up ℤ))]
    [∀ sq : EtaleSquare f',
      ∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).carrier,
      DerivedCategory.DerivedTensor.Right.Has
        (C := RingedSpace.Modules
          ((RingedSpace.Hom.inverseImageBase sq.map.left.toShHom).restrict U.isOpenEmbedding))] (g : Y' ⟶ Y)
    [IsFamily f'] [CohenMacaulay f'] [RelativeDimension f' 1]
    (sq : IsPullback g' f' f g) (C' : RelativeDualizingComplex f') :
    IsIsomorphic
      ((Modules.pullback g').obj (cohomologySheaf C.complex (-1)))
      (cohomologySheaf C'.complex (-1)) :=
  cohomologySheaf_baseChange_of_isFamily f C g' f' g sq C'

end AlgebraicGeometry.AlgebraicSpace.RelativeDualizingComplex
