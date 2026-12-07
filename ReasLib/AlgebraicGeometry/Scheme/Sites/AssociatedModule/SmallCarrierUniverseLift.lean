module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.Grp.Ulift
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Standard
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

/-!
# Carrier universe lifts of associated modules on small sites

This module lifts the module carriers of associated modules on the canonical
small Zariski and étale sites while leaving their coefficient sheaves unchanged.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace SheafOfModules.CarrierUniverseLift

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u})

/-- Lift sections while keeping the coefficient sheaf fixed. -/
abbrev presheaf (M : SheafOfModules.{u} R) : PresheafOfModules.{u + 1} R.obj :=
  RingedSite.Module.carrierLiftPresheaf
    (RingedSite.ofRingSheaf J R) M

/-- ULift of the existing unique amalgamation proves the sheaf condition. -/
theorem isSheaf (M : SheafOfModules.{u} R) :
    Presheaf.IsSheaf J (presheaf R M).presheaf := by
  let e : (presheaf R M).presheaf ≅
      M.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1} :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)
  apply (Presheaf.isSheaf_of_iso_iff e).mpr
  exact Presheaf.isSheaf_comp_of_isSheaf J M.val.presheaf
    AddCommGrpCat.uliftFunctor M.isSheaf

/-- The lifted object has exactly the original scalars. -/
def obj (M : SheafOfModules.{u} R) : SheafOfModules.{u + 1} R :=
  ⟨presheaf R M, isSheaf R M⟩

/-- A module morphism acts on lifted sections by `up ∘ f ∘ down`. -/
def map {M N : SheafOfModules.{u} R} (f : M ⟶ N) : obj R M ⟶ obj R N where
  val := {
    app V := (ModuleCat.uliftFunctor.{u + 1} _).map (f.val.app V)
    naturality := fun g ↦ by
      ext x
      exact congrArg ULift.up (PresheafOfModules.naturality_apply f.val g x.down) }

/-- Carrier enlargement, independent of any enlargement of the coefficient ring. -/
def functor : SheafOfModules.{u} R ⥤ SheafOfModules.{u + 1} R where
  obj := obj R
  map := map R
  map_id := by intro M; ext V x; rfl
  map_comp := by intro M N P f g; ext V x; rfl

instance : (functor R).Additive where
  map_add := by intros; ext V x; rfl

@[simp] theorem restriction_up (M : SheafOfModules.{u} R) {V W : Cᵒᵖ}
    (g : V ⟶ W) (x : M.val.obj V) :
    (obj R M).val.map g (ULift.up x) = ULift.up (M.val.map g x) := rfl

@[simp] theorem map_up {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (V : Cᵒᵖ) (x : M.val.obj V) :
    ((functor R).map f).val.app V (ULift.up x) = ULift.up (f.val.app V x) := rfl

end SheafOfModules.CarrierUniverseLift

namespace AlgebraicGeometry.Scheme.AssociatedModule

/-- On each small chart, identify sections of the pullback of the native
structure module with regular functions, using the canonical pullback unit.
The target is the unit over the original, unlifted coefficient sheaf. -/
def smallUnitChartIso (σ : SmallStandardTopology) (S : Scheme.{u})
    (A : (σ.site S)ᵒᵖ) :
    (small σ S (SheafOfModules.unit S.ringCatSheaf)).val.obj A ≅
      (SheafOfModules.unit (smallStructureSheaf σ S)).val.obj A :=
  (RingedSpace.moduleGlobalSectionsFunctor
    ((σ.toOver S).obj A.unop).left.toRingedSpace).mapIso
      ((Scheme.Modules.pullback ((σ.toOver S).obj A.unop).hom).mapIso
          (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := S.𝒪)) ≪≫
        Scheme.Modules.pullbackUnitIso ((σ.toOver S).obj A.unop).hom ≪≫
        (SheafOfModules.RingedSite.unitIsoTensorUnit
          (𝒪 := ((σ.toOver S).obj A.unop).left.𝒪)).symm)

/-- The chartwise pullback-unit comparison respects every small-site
restriction, with the scalar restriction along the actual chart ring map. -/
theorem smallUnitChartIso_naturality (σ : SmallStandardTopology) (S : Scheme.{u})
    {A B : (σ.site S)ᵒᵖ} (a : A ⟶ B) :
    (small σ S (SheafOfModules.unit S.ringCatSheaf)).val.map a ≫
        (ModuleCat.restrictScalars ((smallStructureSheaf σ S).obj.map a).hom).map
          (smallUnitChartIso σ S B).hom =
      (smallUnitChartIso σ S A).hom ≫
        (SheafOfModules.unit (smallStructureSheaf σ S)).val.map a := by
  sorry

/-- The associated structure module is the native small-site unit. Both
arrows are the global sections of the specified pullback-unit isomorphisms. -/
def smallUnitIso (σ : SmallStandardTopology) (S : Scheme.{u}) :
    small σ S (SheafOfModules.unit S.ringCatSheaf) ≅
      SheafOfModules.unit (smallStructureSheaf σ S) :=
  (SheafOfModules.fullyFaithfulForget (smallStructureSheaf σ S)).preimageIso
    (PresheafOfModules.isoMk (smallUnitChartIso σ S)
      (fun {_ _} a ↦ smallUnitChartIso_naturality σ S a))

@[simp] theorem smallUnitIso_hom_app (σ : SmallStandardTopology) (S : Scheme.{u})
    (A : (σ.site S)ᵒᵖ) :
    (smallUnitIso σ S).hom.val.app A = (smallUnitChartIso σ S A).hom := rfl

@[simp] theorem smallUnitIso_inv_app (σ : SmallStandardTopology) (S : Scheme.{u})
    (A : (σ.site S)ᵒᵖ) :
    (smallUnitIso σ S).inv.val.app A = (smallUnitChartIso σ S A).inv := rfl

/-- Pointwise restriction compatibility for the inverse comparison. -/
theorem smallUnitIso_inv_restrict (σ : SmallStandardTopology) (S : Scheme.{u})
    {A B : (σ.site S)ᵒᵖ} (a : A ⟶ B)
    (x : (SheafOfModules.unit (smallStructureSheaf σ S)).val.obj A) :
    (smallUnitIso σ S).inv.val.app B
        ((SheafOfModules.unit (smallStructureSheaf σ S)).val.map a x) =
      (small σ S (SheafOfModules.unit S.ringCatSheaf)).val.map a
        ((smallUnitIso σ S).inv.val.app A x) :=
  PresheafOfModules.naturality_apply (smallUnitIso σ S).inv.val a x

/-- The objectwise universe lift of the presheaf underlying a small associated module. -/
noncomputable def smallCarrierUniverseLiftPresheaf
    (σ : SmallStandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] :
    _root_.PresheafOfModules.{u + 1} (smallStructureSheaf σ S).obj where
  obj U := (ModuleCat.uliftFunctor.{u + 1} _).obj ((small σ S F).val.obj U)
  map g := (ModuleCat.uliftFunctor.{u + 1} _).map ((small σ S F).val.map g)
  map_id := (SheafOfModules.CarrierUniverseLift.presheaf
    (smallStructureSheaf σ S) (small σ S F)).map_id
  map_comp := (SheafOfModules.CarrierUniverseLift.presheaf
    (smallStructureSheaf σ S) (small σ S F)).map_comp

/-- The carrier-lifted small associated presheaf is objectwise the canonical
module universe lift. -/
theorem smallCarrierUniverseLiftPresheaf_obj
    (σ : SmallStandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] (U : (σ.site S)ᵒᵖ) :
    (smallCarrierUniverseLiftPresheaf σ S F).obj U =
      (ModuleCat.uliftFunctor.{u + 1} _).obj ((small σ S F).val.obj U) := rfl

/-- The objectwise carrier lift of a small associated module remains a sheaf. -/
theorem smallCarrierUniverseLiftPresheaf_isSheaf
    (σ : SmallStandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] :
    Presheaf.IsSheaf (σ.topology S)
      (smallCarrierUniverseLiftPresheaf σ S F).presheaf :=
  SheafOfModules.CarrierUniverseLift.isSheaf (smallStructureSheaf σ S) (small σ S F)

/-- The small associated module with its module carriers lifted by one universe. -/
noncomputable def smallCarrierUniverseLift
    (σ : SmallStandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] :
    SheafOfModules.{u + 1} (smallStructureSheaf σ S) :=
  ⟨smallCarrierUniverseLiftPresheaf σ S F,
    smallCarrierUniverseLiftPresheaf_isSheaf σ S F⟩

/-- The presheaf underlying the carrier-lifted small associated module is its
objectwise carrier lift. -/
theorem smallCarrierUniverseLift_val
    (σ : SmallStandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] :
    (smallCarrierUniverseLift σ S F).val =
      smallCarrierUniverseLiftPresheaf σ S F := rfl

/-- The associated-module carrier lift is canonically the general carrier lift.
This compares fixed-coefficient objects, not coefficient-lifted objects. -/
def smallCarrierUniverseLiftIso (σ : SmallStandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] :
    (SheafOfModules.CarrierUniverseLift.functor (smallStructureSheaf σ S)).obj
      (small σ S F) ≅ smallCarrierUniverseLift σ S F := Iso.refl _

end AlgebraicGeometry.Scheme.AssociatedModule
