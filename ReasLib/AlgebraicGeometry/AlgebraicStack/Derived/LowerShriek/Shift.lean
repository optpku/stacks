module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.SiteComparison

/-!
# Integer shifts and the geometric lower-shriek adjunctions

These structures are constructed from the specified geometric adjunctions and
exact derived inverse images. In particular, the lower-shriek functors and all
source prerequisites are the ones already used in `SiteComparison`.
No instance for an unspecified adjunction is registered.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

section LisseEtale

variable (X : GroupoidsOver S) [AlgebraicStack X]
    [(lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ)))

/-- Integer shifts on the original lower-shriek functor, obtained from its
specified adjunction with exact derived inverse image. -/
instance lisseEtaleModuleLowerShriek.derived.instCommShift :
    (lisseEtaleModuleLowerShriek.derived X hL).CommShift ℤ :=
  (lisseEtaleModuleLowerShriek.derived.adjunction X hL).leftAdjointCommShift ℤ

/-- The specified adjunction is compatible with the induced integer shifts. -/
instance lisseEtaleModuleLowerShriek.derived.adjunction_commShift :
    (lisseEtaleModuleLowerShriek.derived.adjunction X hL).CommShift ℤ :=
  (lisseEtaleModuleLowerShriek.derived.adjunction X hL).commShift_of_rightAdjoint ℤ

/-- Integer-shift formula for the unit of the actual geometric adjunction. -/
theorem lisseEtaleModuleLowerShriek.derived.shift_unit_app (n : ℤ)
    (K : ModuleDerivedLisseEtale X) :
    ((lisseEtaleModuleLowerShriek.derived.adjunction X hL).unit.app K)⟦n⟧' =
      (lisseEtaleModuleLowerShriek.derived.adjunction X hL).unit.app (K⟦n⟧) ≫
        (lisseEtaleModuleInverseImage.derived X).map
          (((lisseEtaleModuleLowerShriek.derived X hL).commShiftIso n).hom.app K) ≫
        ((lisseEtaleModuleInverseImage.derived X).commShiftIso n).hom.app
          ((lisseEtaleModuleLowerShriek.derived X hL).obj K) :=
  (lisseEtaleModuleLowerShriek.derived.adjunction X hL).shift_unit_app n K

/-- Integer-shift formula for the counit of the actual geometric adjunction. -/
theorem lisseEtaleModuleLowerShriek.derived.shift_counit_app (n : ℤ)
    (K : ModuleDerivedEtale X) :
    ((lisseEtaleModuleLowerShriek.derived.adjunction X hL).counit.app K)⟦n⟧' =
      ((lisseEtaleModuleLowerShriek.derived X hL).commShiftIso n).inv.app
          ((lisseEtaleModuleInverseImage.derived X).obj K) ≫
        (lisseEtaleModuleLowerShriek.derived X hL).map
          (((lisseEtaleModuleInverseImage.derived X).commShiftIso n).inv.app K) ≫
        (lisseEtaleModuleLowerShriek.derived.adjunction X hL).counit.app (K⟦n⟧) :=
  (lisseEtaleModuleLowerShriek.derived.adjunction X hL).shift_counit_app n K

/-- Integer shifts on the original lower-shriek functor, obtained from its
specified adjunction with exact derived inverse image. -/
instance lisseEtaleLowerShriekDerivedQCoh.instCommShift :
    (lisseEtaleLowerShriekDerivedQCoh X hL).CommShift ℤ :=
  (lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).leftAdjointCommShift ℤ

/-- The specified adjunction is compatible with the induced integer shifts. -/
instance lisseEtaleLowerShriekDerivedQCoh.adjunction_commShift :
    (lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).CommShift ℤ :=
  (lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).commShift_of_rightAdjoint ℤ

/-- Integer-shift formula for the unit of the actual geometric adjunction. -/
theorem lisseEtaleLowerShriekDerivedQCoh.shift_unit_app (n : ℤ)
    (K : DerivedQCohLisseEtale X) :
    ((lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).unit.app K)⟦n⟧' =
      (lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).unit.app (K⟦n⟧) ≫
        (lisseEtaleInverseImageDerivedLQCohFbc X).map
          (((lisseEtaleLowerShriekDerivedQCoh X hL).commShiftIso n).hom.app K) ≫
        ((lisseEtaleInverseImageDerivedLQCohFbc X).commShiftIso n).hom.app
          ((lisseEtaleLowerShriekDerivedQCoh X hL).obj K) :=
  (lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).shift_unit_app n K

/-- Integer-shift formula for the counit of the actual geometric adjunction. -/
theorem lisseEtaleLowerShriekDerivedQCoh.shift_counit_app (n : ℤ)
    (K : DerivedLQCohFbcEtale X) :
    ((lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).counit.app K)⟦n⟧' =
      ((lisseEtaleLowerShriekDerivedQCoh X hL).commShiftIso n).inv.app
          ((lisseEtaleInverseImageDerivedLQCohFbc X).obj K) ≫
        (lisseEtaleLowerShriekDerivedQCoh X hL).map
          (((lisseEtaleInverseImageDerivedLQCohFbc X).commShiftIso n).inv.app K) ≫
        (lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).counit.app (K⟦n⟧) :=
  (lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).shift_counit_app n K

end LisseEtale

section FlatFppf

variable (X : GroupoidsOver S) [AlgebraicStack X]
    [(flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))

/-- Integer shifts on the original lower-shriek functor, obtained from its
specified adjunction with exact derived inverse image. -/
instance flatFppfModuleLowerShriek.derived.instCommShift :
    (flatFppfModuleLowerShriek.derived X hL).CommShift ℤ :=
  (flatFppfModuleLowerShriek.derived.adjunction X hL).leftAdjointCommShift ℤ

/-- The specified adjunction is compatible with the induced integer shifts. -/
instance flatFppfModuleLowerShriek.derived.adjunction_commShift :
    (flatFppfModuleLowerShriek.derived.adjunction X hL).CommShift ℤ :=
  (flatFppfModuleLowerShriek.derived.adjunction X hL).commShift_of_rightAdjoint ℤ

/-- Integer-shift formula for the unit of the actual geometric adjunction. -/
theorem flatFppfModuleLowerShriek.derived.shift_unit_app (n : ℤ)
    (K : ModuleDerivedFlatFppf X) :
    ((flatFppfModuleLowerShriek.derived.adjunction X hL).unit.app K)⟦n⟧' =
      (flatFppfModuleLowerShriek.derived.adjunction X hL).unit.app (K⟦n⟧) ≫
        (flatFppfModuleInverseImage.derived X).map
          (((flatFppfModuleLowerShriek.derived X hL).commShiftIso n).hom.app K) ≫
        ((flatFppfModuleInverseImage.derived X).commShiftIso n).hom.app
          ((flatFppfModuleLowerShriek.derived X hL).obj K) :=
  (flatFppfModuleLowerShriek.derived.adjunction X hL).shift_unit_app n K

/-- Integer-shift formula for the counit of the actual geometric adjunction. -/
theorem flatFppfModuleLowerShriek.derived.shift_counit_app (n : ℤ)
    (K : ModuleDerived X) :
    ((flatFppfModuleLowerShriek.derived.adjunction X hL).counit.app K)⟦n⟧' =
      ((flatFppfModuleLowerShriek.derived X hL).commShiftIso n).inv.app
          ((flatFppfModuleInverseImage.derived X).obj K) ≫
        (flatFppfModuleLowerShriek.derived X hL).map
          (((flatFppfModuleInverseImage.derived X).commShiftIso n).inv.app K) ≫
        (flatFppfModuleLowerShriek.derived.adjunction X hL).counit.app (K⟦n⟧) :=
  (flatFppfModuleLowerShriek.derived.adjunction X hL).shift_counit_app n K

/-- Integer shifts on the original lower-shriek functor, obtained from its
specified adjunction with exact derived inverse image. -/
instance flatFppfLowerShriekDerivedQCoh.instCommShift :
    (flatFppfLowerShriekDerivedQCoh X hL).CommShift ℤ :=
  (flatFppfLowerShriekDerivedQCoh.adjunction X hL).leftAdjointCommShift ℤ

/-- The specified adjunction is compatible with the induced integer shifts. -/
instance flatFppfLowerShriekDerivedQCoh.adjunction_commShift :
    (flatFppfLowerShriekDerivedQCoh.adjunction X hL).CommShift ℤ :=
  (flatFppfLowerShriekDerivedQCoh.adjunction X hL).commShift_of_rightAdjoint ℤ

/-- Integer-shift formula for the unit of the actual geometric adjunction. -/
theorem flatFppfLowerShriekDerivedQCoh.shift_unit_app (n : ℤ)
    (K : DerivedQCohFlatFppf X) :
    ((flatFppfLowerShriekDerivedQCoh.adjunction X hL).unit.app K)⟦n⟧' =
      (flatFppfLowerShriekDerivedQCoh.adjunction X hL).unit.app (K⟦n⟧) ≫
        (flatFppfInverseImageDerivedLQCohFbc X).map
          (((flatFppfLowerShriekDerivedQCoh X hL).commShiftIso n).hom.app K) ≫
        ((flatFppfInverseImageDerivedLQCohFbc X).commShiftIso n).hom.app
          ((flatFppfLowerShriekDerivedQCoh X hL).obj K) :=
  (flatFppfLowerShriekDerivedQCoh.adjunction X hL).shift_unit_app n K

/-- Integer-shift formula for the counit of the actual geometric adjunction. -/
theorem flatFppfLowerShriekDerivedQCoh.shift_counit_app (n : ℤ)
    (K : DerivedLQCohFbc X) :
    ((flatFppfLowerShriekDerivedQCoh.adjunction X hL).counit.app K)⟦n⟧' =
      ((flatFppfLowerShriekDerivedQCoh X hL).commShiftIso n).inv.app
          ((flatFppfInverseImageDerivedLQCohFbc X).obj K) ≫
        (flatFppfLowerShriekDerivedQCoh X hL).map
          (((flatFppfInverseImageDerivedLQCohFbc X).commShiftIso n).inv.app K) ≫
        (flatFppfLowerShriekDerivedQCoh.adjunction X hL).counit.app (K⟦n⟧) :=
  (flatFppfLowerShriekDerivedQCoh.adjunction X hL).shift_counit_app n K

end FlatFppf

end AlgebraicGeometry.AlgebraicStack
