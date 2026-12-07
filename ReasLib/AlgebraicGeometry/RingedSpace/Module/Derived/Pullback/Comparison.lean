module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.KFlat

/-!
# Derived-to-termwise pullback comparison

For any morphism of ringed spaces, the native cochain counit gives
`Lf*(Q(G)) ⟶ Q(f*(G))`. No flatness or invertibility is asserted here.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u uA vA uB vB

namespace AlgebraicGeometry.RingedSpace

-- Prove the component computations before specializing the category instances to module sheaves.
private theorem native_cochainCounit_app
    {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory A]
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))] (G : CochainComplex A ℤ) :
    (Functor.LeftDerived.Homotopy.cochainCounit F).app G =
      (Functor.LeftDerived.Homotopy.functor F).map
          ((DerivedCategory.quotientCompQhIso A).inv.app G) ≫
        (Functor.LeftDerived.Homotopy.counit F).app
          ((HomotopyCategory.quotient A (up ℤ)).obj G) ≫
        (Functor.Homotopy.cochainIso F).hom.app G := by
  simp [Functor.LeftDerived.Homotopy.cochainCounit]
  erw [Category.id_comp]
  rfl

private theorem native_cochainIso_hom_app
    {A : Type uA} [Category.{vA} A] [Preadditive A]
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (G : CochainComplex A ℤ) :
    (Functor.Homotopy.cochainIso F).hom.app G =
      (DerivedCategory.quotientCompQhIso B).hom.app
        ((F.mapHomologicalComplex (up ℤ)).obj G) := by
  simp [Functor.Homotopy.cochainIso, Functor.mapHomotopyCategoryFactors,
    CategoryTheory.Quotient.lift.isLift]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

variable {X Y : RingedSpace.{u}}

/-- The native total-left-derived cochain counit, specialized to module pullback. -/
abbrev pullbackComplexComparisonNatTrans (f : X ⟶ Y) :
    (DerivedCategory.Q : CochainComplex Y.Modules ℤ ⥤ DerivedCategory Y.Modules) ⋙
        modulePullbackDerived f ⟶
      (Hom.pullback f).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) :=
  Functor.LeftDerived.Homotopy.cochainCounit (Hom.pullback f)

/-- The component comparing derived pullback with localized termwise pullback. -/
def pullbackComplexComparison (f : X ⟶ Y) (G : CochainComplex Y.Modules ℤ) :
    (modulePullbackDerived f).obj (DerivedCategory.Q.obj G) ⟶
      DerivedCategory.Q.obj (((Hom.pullback f).mapHomologicalComplex (up ℤ)).obj G) :=
  (pullbackComplexComparisonNatTrans f).app G

/-- The component is that of the native cochain counit. -/
theorem pullbackComplexComparison_eq_app (f : X ⟶ Y) (G : CochainComplex Y.Modules ℤ) :
    pullbackComplexComparison f G = (pullbackComplexComparisonNatTrans f).app G := rfl

/-- Naturality in the original cochain complex. -/
@[reassoc]
theorem pullbackComplexComparison_naturality (f : X ⟶ Y)
    {G H : CochainComplex Y.Modules ℤ} (a : G ⟶ H) :
    (modulePullbackDerived f).map (DerivedCategory.Q.map a) ≫
        pullbackComplexComparison f H =
      pullbackComplexComparison f G ≫
        DerivedCategory.Q.map (((Hom.pullback f).mapHomologicalComplex (up ℤ)).map a) :=
  (pullbackComplexComparisonNatTrans f).naturality a

/-- The native counit's actual components, including the homotopy-to-cochain comparison. -/
theorem pullbackComplexComparison_eq_cochainCounit (f : X ⟶ Y)
    (G : CochainComplex Y.Modules ℤ) :
    pullbackComplexComparison f G =
      (modulePullbackDerived f).map ((DerivedCategory.quotientCompQhIso Y.Modules).inv.app G) ≫
        ((modulePullbackToDerived f).totalLeftDerivedCounit
          DerivedCategory.Qh (ModuleQis Y)).app
            ((HomotopyCategory.quotient Y.Modules (up ℤ)).obj G) ≫
        (Functor.Homotopy.cochainIso (Hom.pullback f)).hom.app G :=
  native_cochainCounit_app (Hom.pullback f) G

/-- The homotopy quotient factorization has identity components, so the target component
of `cochainIso` is precisely the target derived quotient comparison. -/
theorem pullbackCochainIso_hom_app (f : X ⟶ Y) (G : CochainComplex Y.Modules ℤ) :
    (Functor.Homotopy.cochainIso (Hom.pullback f)).hom.app G =
      (DerivedCategory.quotientCompQhIso X.Modules).hom.app
        (((Hom.pullback f).mapHomologicalComplex (up ℤ)).obj G) :=
  native_cochainIso_hom_app (Hom.pullback f) G

/-- The comparison agrees with the quotient/counit/quotient formula formerly used
at scheme level. This is an equality of the specified maps. -/
theorem pullbackComplexComparison_eq_counit (f : X ⟶ Y) (G : CochainComplex Y.Modules ℤ) :
    pullbackComplexComparison f G =
      (modulePullbackDerived f).map ((DerivedCategory.quotientCompQhIso Y.Modules).inv.app G) ≫
        ((modulePullbackToDerived f).totalLeftDerivedCounit
          DerivedCategory.Qh (ModuleQis Y)).app
            ((HomotopyCategory.quotient Y.Modules (up ℤ)).obj G) ≫
        (DerivedCategory.quotientCompQhIso X.Modules).hom.app
          (((Hom.pullback f).mapHomologicalComplex (up ℤ)).obj G) := by
  rw [pullbackComplexComparison_eq_cochainCounit, pullbackCochainIso_hom_app]
  rfl

/-- On a bounded-above complex with flat terms, the specified native comparison is
invertible. Both computation hypotheses concern the original cochain representative. -/
theorem pullbackComplexComparison_isIso_of_boundedAbove (f : X ⟶ Y)
    (G : CochainComplex Y.Modules ℤ)
    (hFlat : HomologicalComplex.IsTermwiseFlat G)
    (hbounded : CochainComplex.minus Y.Modules G) :
    IsIso (pullbackComplexComparison f G) := by
  letI : Functor.LeftDerived.EverywhereDefined
      (modulePullbackToDerived f) (ModuleQis Y) :=
    RingedSite.Hom.modulePullbackToDerived.everywhereDefined (opensRingedSiteHom f)
  have hcompute := RingedSite.Hom.modulePullbackDerived.BoundedAbove.computesAt
    (opensRingedSiteHom f)
    (K := (HomotopyCategory.quotient Y.Modules (up ℤ)).obj G) hFlat hbounded
  have hcounit := (Functor.LeftDerived.ComputesAt.iff_of_isLocalization
    (modulePullbackToDerived f) (ModuleQis Y)
    ((HomotopyCategory.quotient Y.Modules (up ℤ)).obj G) DerivedCategory.Qh).mp hcompute
  rw [pullbackComplexComparison_eq_counit]
  letI : IsIso (((modulePullbackToDerived f).totalLeftDerivedCounit
      DerivedCategory.Qh (ModuleQis Y)).app
        ((HomotopyCategory.quotient Y.Modules (up ℤ)).obj G)) := hcounit
  exact IsIso.comp_isIso'
    (Functor.map_isIso (modulePullbackDerived f)
      ((DerivedCategory.quotientCompQhIso Y.Modules).inv.app G))
    (IsIso.comp_isIso' hcounit
      (NatIso.hom_app_isIso (DerivedCategory.quotientCompQhIso X.Modules) _))

end AlgebraicGeometry.RingedSpace

end
