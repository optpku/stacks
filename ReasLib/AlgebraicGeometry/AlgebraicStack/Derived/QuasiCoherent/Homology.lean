module

public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Factorization.Homological
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Kernel
public import ReasLib.CategoryTheory.Pretriangulated.Homological.Exact
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.FppfSerreQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent

/-!
# Cohomology of D_QCoh on an algebraic stack

Degree-`i` cohomology on `DerivedLQCohFbc` composed with the Serre quotient
`Q` inverts the Verdier system of parasitic cohomology, and therefore factors
uniquely through `DerivedQCoh` as a cohomological functor
`H^i : DerivedQCoh X ⥤ FppfModules.LQCohFbc.Quotient X`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty CategoryTheory.ObjectProperty.VerdierQuotient
open AlgebraicGeometry.GroupoidsOver
open DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.DerivedQCoh

variable {S : Scheme.{u}}

/-- The composite of lifted cohomology on `DerivedLQCohFbc X` with the Serre
quotient `toQCoh`. -/
def homologyToQCoh (X : GroupoidsOver S) [AlgebraicStack X] (i : ℤ) :
    DerivedLQCohFbc X ⥤ FppfModules.LQCohFbc.Quotient X :=
  Homology.functor (FppfModules.lqcohFbc X) i ⋙ FppfModules.LQCohFbc.toQCoh X

/-- `homologyToQCoh X i` is lifted cohomology postcomposed with `toQCoh`. -/
theorem homologyToQCoh_eq (X : GroupoidsOver S) [AlgebraicStack X] (i : ℤ) :
    homologyToQCoh X i =
      Homology.functor (FppfModules.lqcohFbc X) i ⋙
        FppfModules.LQCohFbc.toQCoh X := rfl

/-- The composite of lifted cohomology on `DerivedLQCohFbc X` with the Serre
quotient `toQCoh` is homological. -/
instance homologyToQCoh.instIsHomological (X : GroupoidsOver S)
    [AlgebraicStack X] (i : ℤ) :
    (homologyToQCoh X i).IsHomological := by
  letI : PreservesFiniteLimits (FppfModules.LQCohFbc.toQCoh X) :=
    (FppfModules.LQCohFbc.toQCoh_exact X).1
  letI : PreservesFiniteColimits (FppfModules.LQCohFbc.toQCoh X) :=
    (FppfModules.LQCohFbc.toQCoh_exact X).2
  change (Homology.functor (FppfModules.lqcohFbc X) i ⋙
    FppfModules.LQCohFbc.toQCoh X).IsHomological
  let G : FppfModules.LQCohFbc X ⥤ₑ FppfModules.LQCohFbc.Quotient X :=
    ExactFunctor.of (FppfModules.LQCohFbc.toQCoh X)
  exact Functor.isHomological_comp_exact
    (Homology.functor (FppfModules.lqcohFbc X) i) G

/-- Objects with parasitic cohomology lie in the homological kernel of
`homologyToQCoh X i`. -/
theorem derivedParasitic_le_homologicalKernel (X : GroupoidsOver S)
    [AlgebraicStack X] (i : ℤ) :
    derivedParasitic X ≤ (homologyToQCoh X i).homologicalKernel := by
  intro E hE
  intro n
  change IsZero ((FppfModules.LQCohFbc.toQCoh X).obj
    ((Homology.functor (FppfModules.lqcohFbc X) i).obj (E⟦n⟧)))
  rw [FppfModules.LQCohFbc.toQCoh_isZero_iff]
  have hEn : derivedParasitic X (E⟦n⟧) :=
    (ObjectProperty.prop_shift_iff_of_isStableUnderShift
      (derivedParasitic X) E n).2 hE
  exact (FppfModules.LQCohFbc.parasitic_iff _).2
    ((derivedParasitic_iff (E⟦n⟧)).1 hEn i)

/-- The composite `homologyToQCoh X i` inverts the Verdier system of parasitic
cohomology. -/
theorem homologyToQCoh_inverts_trW (X : GroupoidsOver S)
    [AlgebraicStack X] (i : ℤ) :
    (derivedParasitic X).trW.IsInvertedBy (homologyToQCoh X i) :=
  VerdierQuotient.trW_isInvertedBy_of_le_homologicalKernel
    (derivedParasitic X) (homologyToQCoh X i)
    (derivedParasitic_le_homologicalKernel X i)

/-- Degree-wise cohomology on the parasitic Verdier quotient, valued in the
Serre localization of locally quasi-coherent fppf modules with flat base change. -/
def homologyFunctor (X : GroupoidsOver S) [AlgebraicStack X] (i : ℤ) :
    DerivedQCoh X ⥤ FppfModules.LQCohFbc.Quotient X :=
  Homological.factor (derivedParasitic X) (homologyToQCoh X i)
    (homologyToQCoh_inverts_trW X i)

/-- `homologyFunctor X i` is a homological functor. -/
instance homologyFunctor.instIsHomological (X : GroupoidsOver S)
    [AlgebraicStack X] (i : ℤ) :
    (homologyFunctor X i).IsHomological := by
  exact Homological.factor.isHomological (derivedParasitic X)
    (homologyToQCoh X i) (homologyToQCoh_inverts_trW X i)

/-- The canonical comparison identifying
`quotientFunctor X ⋙ homologyFunctor X i` with `homologyToQCoh X i`. -/
def homologyFunctor_comp_quotientFunctor (X : GroupoidsOver S)
    [AlgebraicStack X] (i : ℤ) :
    quotientFunctor X ⋙ homologyFunctor X i ≅ homologyToQCoh X i :=
  Homological.factor.facIso (derivedParasitic X) (homologyToQCoh X i)
    (homologyToQCoh_inverts_trW X i)

/-- Strict factorization of `homologyFunctor X i` through
`quotientFunctor X`. -/
theorem homologyFunctor_fac (X : GroupoidsOver S) [AlgebraicStack X]
    (i : ℤ) :
    quotientFunctor X ⋙ homologyFunctor X i = homologyToQCoh X i :=
  Homological.factor.fac (derivedParasitic X) (homologyToQCoh X i)
    (homologyToQCoh_inverts_trW X i)

/-- An object of the parasitic Verdier quotient is zero if and only if all
of its cohomology objects in the parasitic Serre localization vanish. -/
theorem isZero_iff_homology {X : GroupoidsOver S} [AlgebraicStack X]
    (E : DerivedQCoh X) :
    IsZero E ↔ ∀ i : ℤ, IsZero ((homologyFunctor X i).obj E) := by
  constructor
  · intro hE i
    exact (homologyFunctor X i).map_isZero hE
  · intro hH
    let K : DerivedLQCohFbc X := (quotientFunctor X).objPreimage E
    have hK : derivedParasitic X K := by
      rw [derivedParasitic_iff]
      intro n
      have hq : IsZero ((homologyFunctor X n).obj
          ((quotientFunctor X).obj K)) :=
        (hH n).of_iso ((homologyFunctor X n).mapIso
          ((quotientFunctor X).objObjPreimageIso E))
      have hto : IsZero ((homologyToQCoh X n).obj K) :=
        hq.of_iso ((homologyFunctor_comp_quotientFunctor X n).app K)
      exact (FppfModules.LQCohFbc.parasitic_iff _).2 ((FppfModules.LQCohFbc.toQCoh_isZero_iff _).1 hto)
    have hzero : IsZero ((quotientFunctor X).obj K) :=
      (VerdierQuotient.mem_kernel_iff_of_isLocalization (derivedParasitic X)
          (quotientFunctor X) K).2 hK
    exact hzero.of_iso ((quotientFunctor X).objObjPreimageIso E).symm

/-- Degree-wise cohomology on the derived category of quasi-coherent modules,
valued in quasi-coherent fppf modules. -/
def cohomologyFunctor (X : GroupoidsOver S) [AlgebraicStack X] (i : ℤ) :
    DerivedQCoh X ⥤ GroupoidsOver.QCoh X :=
  homologyFunctor X i ⋙ FppfModules.LQCohFbc.quotientToQCoh X

/-- Pulling quasi-coherent cohomology back along the Verdier quotient gives
lifted cohomology followed by the fppf quasi-coherent coreflector. -/
def cohomologyFunctor_comp_quotientFunctor (X : GroupoidsOver S)
    [AlgebraicStack X] (i : ℤ) :
    quotientFunctor X ⋙ cohomologyFunctor X i ≅
      Homology.functor (FppfModules.lqcohFbc X) i ⋙
        FppfModules.LQCohFbc.coreflector X :=
  (Functor.associator (quotientFunctor X) (homologyFunctor X i)
    (FppfModules.LQCohFbc.quotientToQCoh X)).symm ≪≫
  Functor.isoWhiskerRight (homologyFunctor_comp_quotientFunctor X i)
    (FppfModules.LQCohFbc.quotientToQCoh X) ≪≫
  Functor.associator (Homology.functor (FppfModules.lqcohFbc X) i)
    (FppfModules.LQCohFbc.toQCoh X) (FppfModules.LQCohFbc.quotientToQCoh X) ≪≫
  Functor.isoWhiskerLeft (Homology.functor (FppfModules.lqcohFbc X) i)
    (FppfModules.LQCohFbc.toQCoh_comp_quotientToQCoh X)

/-- Quasi-coherent cohomology in each degree is a homological functor. -/
instance cohomologyFunctor.instIsHomological (X : GroupoidsOver S)
    [AlgebraicStack X] (i : ℤ) :
    (cohomologyFunctor X i).IsHomological := by
  letI : PreservesFiniteLimits (FppfModules.LQCohFbc.quotientToQCoh X) :=
    (FppfModules.LQCohFbc.quotientToQCoh_exact X).1
  letI : PreservesFiniteColimits (FppfModules.LQCohFbc.quotientToQCoh X) :=
    (FppfModules.LQCohFbc.quotientToQCoh_exact X).2
  let G : FppfModules.LQCohFbc.Quotient X ⥤ₑ GroupoidsOver.QCoh X :=
    ExactFunctor.of (FppfModules.LQCohFbc.quotientToQCoh X)
  exact Functor.isHomological_comp_exact (homologyFunctor X i) G

/-- An object of the derived category of quasi-coherent modules is zero if
and only if every quasi-coherent cohomology object vanishes. -/
theorem isZero_iff_cohomology {X : GroupoidsOver S} [AlgebraicStack X]
    (E : DerivedQCoh X) :
    IsZero E ↔ ∀ i : ℤ, IsZero ((cohomologyFunctor X i).obj E) := by
  change IsZero E ↔ ∀ i : ℤ,
    IsZero ((FppfModules.LQCohFbc.quotientToQCoh X).obj
      ((homologyFunctor X i).obj E))
  rw [isZero_iff_homology]
  constructor
  · intro h i
    exact (FppfModules.LQCohFbc.quotientToQCoh_isZero_iff _).2 (h i)
  · intro h i
    exact (FppfModules.LQCohFbc.quotientToQCoh_isZero_iff _).1 (h i)

end AlgebraicGeometry.AlgebraicStack.DerivedQCoh
