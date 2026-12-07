module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import ReasLib.AlgebraicGeometry.Curve.StableOfGenus
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Stable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Curve

/-- A smooth projective curve over the fraction field of a discrete valuation ring,
with only constant global functions and genus at least two, acquires a proper stable
family of the same genus after a discrete valuation ring extension inducing a finite
separable extension of fraction fields. -/
theorem existsStableFamilyAfterDVRExtension
    (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C : SchemeOverField K) [Curve C] [Smooth C.hom] [Projective C.hom]
    (h_globalSections : Function.Bijective (Scheme.Hom.globalSectionsMap C.hom))
    (g : ℕ)
    (h_genus :
      SchemeOverField.genus C (AlgebraicGeometry.topologicalKrullDim_eq_one C)
        h_globalSections = g)
    (hg : 2 ≤ g) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R')
      (_ : Algebra R R') (_ : IsExtensionOfDiscreteValuationRings R R')
      (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Algebra R K')
      (_ : Algebra R' K') (_ : IsScalarTower R K K') (_ : IsScalarTower R R' K')
      (_ : IsFractionRing R' K') (_ : FiniteDimensional K K')
      (_ : Algebra.IsSeparable K K')
      (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of R'))
      (genericFiberIso :
        FieldExtension.Over.baseChange K K' C ≅ Over.mk
          (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R' K'))))),
      IsProper f ∧ IsStableFamily f ∧ IsStableFamilyOfGenus g f := sorry

/-- A smooth projective curve over the fraction field of a discrete valuation ring,
with only constant global functions and genus at least two, acquires a proper stable
family of the same genus over the integral closure of the ring in a finite separable
extension of its fraction field. -/
theorem existsStableFamilyOverIntegralClosure
    (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C : SchemeOverField K) [Curve C] [Smooth C.hom] [Projective C.hom]
    (h_globalSections : Function.Bijective (Scheme.Hom.globalSectionsMap C.hom))
    (g : ℕ)
    (h_genus :
      SchemeOverField.genus C (AlgebraicGeometry.topologicalKrullDim_eq_one C)
        h_globalSections = g)
    (hg : 2 ≤ g) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L)
      (_ : IsScalarTower R K L) (_ : FiniteDimensional K L)
      (_ : Algebra.IsSeparable K L)
      (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of (integralClosure R L)))
      (genericFiberIso :
        FieldExtension.Over.baseChange K L C ≅ Over.mk
          (pullback.snd f (Spec.map (CommRingCat.ofHom
            (algebraMap (integralClosure R L) L))))),
      IsProper f ∧ IsStableFamily f ∧ IsStableFamilyOfGenus g f := sorry


/-- The stable-reduction family, with its generic-fibre marking, belongs to
the same fixed-genus locus in the canonical category of curve families. -/
theorem existsStableFamilyAfterDVRExtension_moduli
    (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C : SchemeOverField K) [Curve C] [Smooth C.hom] [Projective C.hom]
    (h_globalSections : Function.Bijective (Scheme.Hom.globalSectionsMap C.hom))
    (g : ℕ)
    (h_genus :
      SchemeOverField.genus C (AlgebraicGeometry.topologicalKrullDim_eq_one C)
        h_globalSections = g)
    (hg : 2 ≤ g) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R')
      (_ : Algebra R R') (_ : IsExtensionOfDiscreteValuationRings R R')
      (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Algebra R K')
      (_ : Algebra R' K') (_ : IsScalarTower R K K') (_ : IsScalarTower R R' K')
      (_ : IsFractionRing R' K') (_ : FiniteDimensional K K')
      (_ : Algebra.IsSeparable K K')
      (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of R'))
      (genericFiberIso :
        FieldExtension.Over.baseChange K K' C ≅ Over.mk
          (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R' K'))))),
      ∃ (hproper : IsProper f) (hstable : IsStableFamily f),
        IsStableFamilyOfGenus g f ∧
          AlgebraicSpace.Spaces.Curves.stableOfGenus g (Spec (CommRingCat.of R'))
            (@AlgebraicSpace.Spaces.Curves.mkOfStableScheme _ _ f hproper hstable) := by
  obtain ⟨R', hR', hdom, hdvr, hRR', hext, K', hK', hKK', hRK', hR'K', htower, htower', hfrac, hfin, hsep, Y, f, e, hp, hs, hgen⟩ :=
    existsStableFamilyAfterDVRExtension R K C h_globalSections g h_genus hg
  refine ⟨R', hR', hdom, hdvr, hRR', hext, K', hK', hKK', hRK', hR'K', htower, htower', hfrac, hfin, hsep, Y, f, e, hp, hs, hgen, ?_⟩
  exact @AlgebraicSpace.Spaces.Curves.stableOfGenus_mkOfStableScheme
    _ _ g f hp hs hgen


/-- The stable-reduction family, with its generic-fibre marking, belongs to
the same fixed-genus locus in the canonical category of curve families. -/
theorem existsStableFamilyOverIntegralClosure_moduli
    (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C : SchemeOverField K) [Curve C] [Smooth C.hom] [Projective C.hom]
    (h_globalSections : Function.Bijective (Scheme.Hom.globalSectionsMap C.hom))
    (g : ℕ)
    (h_genus :
      SchemeOverField.genus C (AlgebraicGeometry.topologicalKrullDim_eq_one C)
        h_globalSections = g)
    (hg : 2 ≤ g) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L)
      (_ : IsScalarTower R K L) (_ : FiniteDimensional K L)
      (_ : Algebra.IsSeparable K L)
      (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of (integralClosure R L)))
      (genericFiberIso :
        FieldExtension.Over.baseChange K L C ≅ Over.mk
          (pullback.snd f (Spec.map (CommRingCat.ofHom
            (algebraMap (integralClosure R L) L))))),
      ∃ (hproper : IsProper f) (hstable : IsStableFamily f),
        IsStableFamilyOfGenus g f ∧
          AlgebraicSpace.Spaces.Curves.stableOfGenus g (Spec (CommRingCat.of  (integralClosure R L)))
            (@AlgebraicSpace.Spaces.Curves.mkOfStableScheme _ _ f hproper hstable) := by
  obtain ⟨L, hL, hKL, hRL, htower, hfin, hsep, Y, f, e, hp, hs, hgen⟩ :=
    existsStableFamilyOverIntegralClosure R K C h_globalSections g h_genus hg
  refine ⟨L, hL, hKL, hRL, htower, hfin, hsep, Y, f, e, hp, hs, hgen, ?_⟩
  exact @AlgebraicSpace.Spaces.Curves.stableOfGenus_mkOfStableScheme
    _ _ g f hp hs hgen

end AlgebraicGeometry.Curve
