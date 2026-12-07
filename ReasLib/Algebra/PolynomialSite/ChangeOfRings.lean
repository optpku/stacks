module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.RingedSite.PolynomialAugmentation
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Point
public import ReasLib.Algebra.Category.ModuleCat.Ulift.Colimits

/-!
# Derived change of rings on the polynomial site

Derived extension of scalars from the polynomial structure sheaf to the constant
target ring preserves additive derived lower shriek to a point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite.Hom
open scoped CategoryTheory

-- Pin the standard localization already used by `ModuleDerived`, also for the small
-- module-valued presheaf category in the coefficient bridge.
attribute [local instance] HasDerivedCategory.standard

noncomputable section

universe u

namespace CommAlgCat.Over.Polynomial.Site

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- A small `B`-module presheaf, lifted sectionwise to a module over the existing
constant lifted ring sheaf. Scalars act by `(r • m).down = r.down • m.down`. -/
noncomputable def liftConstantModule
    (F : (Algebra.PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) :
    RingedSite.ModuleCat.{u + 1} (constantRingedSite A B) where
  val := @PresheafOfModules.ofPresheaf.{u + 1, u, u + 1, u + 1}
    (Algebra.PolynomialSite A B) inferInstance
    (constantRingedSite A B).structureSheaf.obj
    (F ⋙ forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u} ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u})
    (fun X => by
      change Module (ULift.{u + 1} B) (ULift.{u + 1} (F.obj X))
      infer_instance)
    (fun {X Y} f (r : ULift.{u + 1} B) (m : ULift.{u + 1} (F.obj X)) => by
      change ULift.up ((F.map f).hom (r.down • m.down)) =
        ULift.up (r.down • (F.map f).hom m.down)
      exact congrArg ULift.up ((F.map f).hom.map_smul r.down m.down))
  isSheaf := Presheaf.isSheaf_bot _

/-- The sectionwise coefficient lift, on morphisms as well as objects. -/
noncomputable def liftConstantModules :
    ((Algebra.PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) ⥤
      RingedSite.ModuleCat.{u + 1} (constantRingedSite A B) where
  obj := liftConstantModule A B
  map {F G} φ := ⟨PresheafOfModules.homMk
    (Functor.whiskerRight φ
      (forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u}))
        (fun X (r : ULift.{u + 1} B) (m : ULift.{u + 1} (F.obj X)) => by
          change ULift.up ((φ.app X).hom (r.down • m.down)) =
            ULift.up (r.down • (φ.app X).hom m.down)
          exact congrArg ULift.up ((φ.app X).hom.map_smul r.down m.down))⟩
  map_id F := by ext X x; rfl
  map_comp φ ψ := by ext X x; rfl

/-- Forgetting the lifted constant module is exactly the usual additive universe lift. -/
@[simp] theorem liftConstantModule_underlying
    (F : (Algebra.PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) :
    (underlyingAbelianPresheafFunctor.{u + 1} (constantRingedSite A B)).obj
        (liftConstantModule A B F) =
      F ⋙ forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u} := rfl

variable [hColimits : HasColimitsOfShape (Algebra.PolynomialSite A B)ᵒᵖ AddCommGrpCat.{u + 1}]
variable [hDerived : Functor.HasLeftDerivedFunctor
    (categoryOverPointColimitToDerived (Algebra.PolynomialSite A B) AddCommGrpCat.{u + 1})
    (HomotopyCategory.quasiIso ((Algebra.PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u + 1})
      (ComplexShape.up ℤ))]

/-- Additive derived lower shriek of modules over the polynomial structure sheaf. -/
noncomputable abbrev lowerShriek :
    ModuleDerived.{u + 1} (ringedSite A B) ⥤ DerivedCategory AddCommGrpCat.{u + 1} :=
  @DerivedPoint.lowerShriek.{u + 1, u + 1, u, u + 1} (ringedSite A B)
    inferInstance inferInstance inferInstance
    sheafToPresheaf_bot_preservesFiniteColimits hColimits hDerived

/-- Additive derived lower shriek of modules over the constant target ring sheaf. -/
noncomputable abbrev lowerShriekConstant :
    ModuleDerived.{u + 1} (constantRingedSite A B) ⥤
      DerivedCategory AddCommGrpCat.{u + 1} :=
  @DerivedPoint.lowerShriek.{u + 1, u + 1, u, u + 1} (constantRingedSite A B)
    inferInstance inferInstance inferInstance
    sheafToPresheaf_bot_preservesFiniteColimits hColimits hDerived

/-- Derived extension of scalars along the augmentation from the polynomial
structure sheaf to the constant target ring sheaf. -/
noncomputable abbrev changeOfRings :
    ModuleDerived.{u + 1} (ringedSite A B) ⥤
      ModuleDerived.{u + 1} (constantRingedSite A B) :=
  DerivedPoint.Chaotic.Comm.tensor.{u + 1, u + 1, u, u + 1} (structureSheafMapLift A B)

/-- The derived object with a polynomial structure-sheaf module in degree zero. -/
noncomputable abbrev single (F : RingedSite.ModuleCat.{u + 1} (ringedSite A B)) :
    ModuleDerived.{u + 1} (ringedSite A B) :=
  (@DerivedCategory.singleFunctor (RingedSite.ModuleCat.{u + 1} (ringedSite A B))
      inferInstance inferInstance
      (moduleCat_hasDerivedCategory.{u + 1, u + 1, u, u + 1} (ringedSite A B))
      (0 : ℤ)).obj F

/-- The augmentation-induced map from the derived lower shriek of the structure
sheaf to that of the constant target ring sheaf. -/
noncomputable abbrev unitComparison :=
  DerivedPoint.Chaotic.Comm.unitComparison (structureSheafMapLift A B)

/-- The augmentation induces an isomorphism on the derived lower shriek of the
unit module. -/
instance structureSheafMap_unitComparison_isIso : IsIso (unitComparison A B) :=
  sorry

set_option maxHeartbeats 1000000 in
/-- The comparison for 08QJ is the unique natural transformation satisfying the
extension/restriction-unit equation on homotopy complexes, and it is invertible.
Keeping this as a proposition avoids selecting comparison data from a deferred proof. -/
theorem lowerShriek_changeOfRings_canonical :
    ∃! c : lowerShriek A B ⟶ changeOfRings A B ⋙ lowerShriekConstant A B,
      DerivedPoint.Chaotic.tensor.IsLowerShriekComparison
        (C := Algebra.PolynomialSite A B)
        (O := (structureSheafLift A B).ringSheafOfComm)
        (O' := (constantRingSheafLift A B).ringSheafOfComm)
        (CategoryTheory.Sheaf.ringSheafOfCommMap
          (𝒪₁ := structureSheafLift A B) (𝒪₂ := constantRingSheafLift A B)
          (structureSheafMapLift A B)) c ∧
      IsIso c := by
  sorry

/-- Derived extension of scalars along the polynomial augmentation preserves
additive derived lower shriek for every derived module. -/
theorem lowerShriek_changeOfRings (K : ModuleDerived.{u + 1} (ringedSite A B)) :
    IsIsomorphic ((lowerShriek A B).obj K)
      ((lowerShriekConstant A B).obj ((changeOfRings A B).obj K)) :=
  by
    obtain ⟨c, hc, _⟩ := lowerShriek_changeOfRings_canonical A B
    letI := hc.2
    exact ⟨(asIso c).app K⟩

/-- Derived extension of scalars along the polynomial augmentation preserves
additive derived lower shriek for every module placed in degree zero. -/
theorem lowerShriek_changeOfRings_obj
    (F : RingedSite.ModuleCat.{u + 1} (ringedSite A B)) :
    IsIsomorphic ((lowerShriek A B).obj (single A B F))
      ((lowerShriekConstant A B).obj ((changeOfRings A B).obj (single A B F))) :=
  lowerShriek_changeOfRings A B (single A B F)

/-- The coefficient-universe bridge to 08PU, natural in every small `B`-module presheaf.
It uses the same small-module derived-colimit hypotheses as 08PU and the existing enlarged
additive lower shriek of 08QJ. No inverse equivalence of sheaf presentations is selected. -/
theorem lowerShriekConstant_lift
    [HasColimitsOfShape (Algebra.PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
    [Functor.HasLeftDerivedFunctor
      (categoryOverPointColimitToDerived (Algebra.PolynomialSite A B) (ModuleCat.{u} B))
      (HomotopyCategory.quasiIso
        ((Algebra.PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (ComplexShape.up ℤ))] :
    IsIsomorphic
      (liftConstantModules A B ⋙
        DerivedCategory.singleFunctor
          (RingedSite.ModuleCat.{u + 1} (constantRingedSite A B)) (0 : ℤ) ⋙
        lowerShriekConstant A B)
      (DerivedCategory.singleFunctor
          ((Algebra.PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (0 : ℤ) ⋙
        categoryOverPointDerivedColimit (Algebra.PolynomialSite A B) (ModuleCat.{u} B) ⋙
        ModuleCat.forgetDerived B ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u}.mapDerivedCategory) := by
  sorry

end CommAlgCat.Over.Polynomial.Site
