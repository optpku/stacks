module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition.ExactFirst

/-!
# Derived pullback on stalks

This module identifies the stalk of a derived pullback with derived extension of scalars
between the corresponding stalk rings.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor.LeftDerived.Homotopy.Composition

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.modulePullbackDerived.Stalk

variable {Y Z : RingedSpace.{u}} (p : Y ⟶ Z) (y : Y)

/-- The pullback-stalk isomorphism is natural in the source module. -/
theorem naturality {M N : Z.Modules} (φ : M ⟶ N) :
    ((RingedSpace.stalkModuleFunctor (p.hom.base y) ⋙
        ModuleCat.extendScalars (p.hom.stalkMap y).hom).map φ) ≫
          (RingedSpace.Hom.pullbackStalkIso p N y).hom =
      (RingedSpace.Hom.pullbackStalkIso p M y).hom ≫
        ((RingedSpace.Hom.pullback p ⋙ RingedSpace.stalkModuleFunctor y).map φ) := sorry

/-- Pullback followed by a stalk is naturally identified with extension of the source stalk. -/
noncomputable def underivedIso :
    RingedSpace.stalkModuleFunctor (p.hom.base y) ⋙
        ModuleCat.extendScalars (p.hom.stalkMap y).hom ≅
      RingedSpace.Hom.pullback p ⋙ RingedSpace.stalkModuleFunctor y :=
  NatIso.ofComponents (fun M ↦ RingedSpace.Hom.pullbackStalkIso p M y)
    (fun φ ↦ naturality p y φ)

/-- The canonical counit for taking a derived stalk and then extending scalars. -/
noncomputable def extensionRouteCounit :
    (DerivedCategory.Qh : HomotopyCategory Z.Modules (ComplexShape.up ℤ) ⥤
        DerivedCategory Z.Modules) ⋙
        (RingedSpace.ModuleDerived.Stalk.functor (p.hom.base y) ⋙
          ModuleCat.derivedExtensionOfScalars (p.hom.stalkMap y).hom) ⟶
      Functor.Homotopy.toDerived
        (RingedSpace.stalkModuleFunctor (p.hom.base y) ⋙
          ModuleCat.extendScalars (p.hom.stalkMap y).hom) :=
  ExactFirst.counit
    (ExactFunctor.of (RingedSpace.stalkModuleFunctor (p.hom.base y)))
    (ModuleCat.extendScalars (p.hom.stalkMap y).hom)

/-- The canonical counit for derived pullback followed by the exact stalk functor. -/
noncomputable def pullbackRouteCounit :
    (DerivedCategory.Qh : HomotopyCategory Z.Modules (ComplexShape.up ℤ) ⥤
        DerivedCategory Z.Modules) ⋙
        (RingedSpace.modulePullbackDerived p ⋙
          RingedSpace.ModuleDerived.Stalk.functor y) ⟶
      Functor.Homotopy.toDerived
        (RingedSpace.Hom.pullback p ⋙ RingedSpace.stalkModuleFunctor y) :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      ((RingedSpace.modulePullbackToDerived p).totalLeftDerivedCounit
        DerivedCategory.Qh (RingedSpace.ModuleQis Z)) _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _
      (RingedSpace.stalkModuleFunctor y).mapDerivedCategoryFactorsh.hom ≫
    (toDerivedIso
      (RingedSpace.stalkModuleFunctor y) (RingedSpace.Hom.pullback p)
      (RingedSpace.Hom.pullback p ⋙ RingedSpace.stalkModuleFunctor y) (Iso.refl _)).inv

/-- The derived stalk-extension route has the universal property of the derived composite. -/
instance extensionRouteIsLeftDerived :
    (RingedSpace.ModuleDerived.Stalk.functor (p.hom.base y) ⋙
      ModuleCat.derivedExtensionOfScalars (p.hom.stalkMap y).hom).IsLeftDerivedFunctor
        (extensionRouteCounit p y) (RingedSpace.ModuleQis Z) := sorry

/-- The derived-pullback-then-stalk route has the universal property of the derived composite. -/
instance pullbackRouteIsLeftDerived :
    (RingedSpace.modulePullbackDerived p ⋙
      RingedSpace.ModuleDerived.Stalk.functor y).IsLeftDerivedFunctor
        (pullbackRouteCounit p y) (RingedSpace.ModuleQis Z) := sorry

/-- Derived pullback followed by a stalk is canonically identified with derived scalar
extension of the source stalk. -/
noncomputable def iso :
    RingedSpace.ModuleDerived.Stalk.functor (p.hom.base y) ⋙
        ModuleCat.derivedExtensionOfScalars (p.hom.stalkMap y).hom ≅
      RingedSpace.modulePullbackDerived p ⋙
        RingedSpace.ModuleDerived.Stalk.functor y :=
  Functor.leftDerivedNatIso
    (RingedSpace.ModuleDerived.Stalk.functor (p.hom.base y) ⋙
      ModuleCat.derivedExtensionOfScalars (p.hom.stalkMap y).hom)
    (RingedSpace.modulePullbackDerived p ⋙
      RingedSpace.ModuleDerived.Stalk.functor y)
    (extensionRouteCounit p y) (pullbackRouteCounit p y)
    (RingedSpace.ModuleQis Z)
    (Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryIso (underivedIso p y))
      (DerivedCategory.Qh : HomotopyCategory (ModuleCat (Y.presheaf.stalk y))
        (ComplexShape.up ℤ) ⥤ DerivedCategory (ModuleCat (Y.presheaf.stalk y))))

end AlgebraicGeometry.RingedSpace.modulePullbackDerived.Stalk


namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Stalk

open TopologicalSpace

variable {X : RingedSpace.{u}}

/-- The ordinary module germ, with its section-ring scalar structure retained. -/
def sectionsGerm (U : Opens X.carrier) (x : X) (hx : x ∈ U) :
    moduleSectionsEvaluationFunctor X U ⟶
      stalkModuleFunctor x ⋙ ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom where
  app M := PresheafOfModules.germToStalk M.val x U hx
  naturality {M N} f := by
    ext m
    exact (SheafOfModules.stalkFunctorOfCommRing_map_germ f U x hx m).symm

/-- Apply the module germ degreewise and use the exact stalk and scalar-restriction
localization comparisons. This fixes the cochain map before invoking the derived universal
property. -/
def sectionsGermCochain (U : Opens X.carrier) (x : X) (hx : x ∈ U) :
    moduleSectionsAtOpenToDerived X U ⟶
      DerivedCategory.Q ⋙
        (functor x ⋙ ModuleCat.derivedRestrictionOfScalars
          (X.presheaf.germ U x hx).hom) :=
  Functor.whiskerRight
      (NatTrans.mapHomologicalComplex (sectionsGerm U x hx) (ComplexShape.up ℤ))
      DerivedCategory.Q ≫
    (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso
        (F := stalkModuleFunctor x)
        (G := ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom)
        (Iso.refl _) (ComplexShape.up ℤ)).symm DerivedCategory.Q).hom ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _
      (ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom).mapDerivedCategoryFactors.inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (stalkModuleFunctor x).mapDerivedCategoryFactors.inv _ ≫
    (Functor.associator _ _ _).hom

/-- The canonical derived germ, still viewed over the section ring. -/
def sectionsGermDerived (U : Opens X.carrier) (x : X) (hx : x ∈ U) :
    moduleDerivedSectionsAtOpen X U ⟶
      functor x ⋙ ModuleCat.derivedRestrictionOfScalars (X.presheaf.germ U x hx).hom :=
  (moduleDerivedSectionsAtOpen X U).rightDerivedDesc
    (moduleSectionsAtOpenDerivedUnit X U)
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
    _ (sectionsGermCochain U x hx)

/-- The derived germ is the unique extension of the specified degreewise germ. -/
theorem sectionsGermDerived_fac (U : Opens X.carrier) (x : X) (hx : x ∈ U) :
    moduleSectionsAtOpenDerivedUnit X U ≫
      Functor.whiskerLeft DerivedCategory.Q (sectionsGermDerived U x hx) =
        sectionsGermCochain U x hx := by
  apply Functor.rightDerived_fac

/-- The canonical localization-to-stalk map is adjoint to the derived germ.
No representative object or unspecified isomorphism is selected. -/
def localizationMap (U : Opens X.carrier) (x : X) (hx : x ∈ U)
    (K : ModuleDerived X) :
    (ModuleCat.derivedExtensionOfScalars (X.presheaf.germ U x hx).hom).obj
        ((moduleDerivedSectionsAtOpen X U).obj K) ⟶ obj K x :=
  (ModuleCat.derivedExtensionRestrictionAdjunction (X.presheaf.germ U x hx).hom).homEquiv
    _ _ |>.symm ((sectionsGermDerived U x hx).app K)


set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical localization-to-stalk comparison. -/
theorem localizationMap_naturality (U : Opens X.carrier) (x : X) (hx : x ∈ U)
    {K L : ModuleDerived X} (a : K ⟶ L) :
    (ModuleCat.derivedExtensionOfScalars (X.presheaf.germ U x hx).hom).map
        ((moduleDerivedSectionsAtOpen X U).map a) ≫ localizationMap U x hx L =
      localizationMap U x hx K ≫ (functor x).map a := by
  apply (ModuleCat.derivedExtensionRestrictionAdjunction
    (X.presheaf.germ U x hx).hom).homEquiv_naturality_right_square
  exact (sectionsGermDerived U x hx).naturality a

end AlgebraicGeometry.RingedSpace.ModuleDerived.Stalk

end
