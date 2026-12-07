module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Universe lift and restriction of scalars -/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v v'

namespace ModuleCat

/-- Scalar restriction commutes with the canonical module lift, with independent
coefficient and section universes. Both components are the identity on `ULift`. -/
def uliftRestrictScalarsIsoOfUniverses {A B : Type u} [Ring A] [Ring B] (σ : A →+* B) :
    ModuleCat.restrictScalars.{v} σ ⋙ ModuleCat.uliftFunctor.{v', v} A ≅
      ModuleCat.uliftFunctor.{v', v} B ⋙ ModuleCat.restrictScalars.{max v v'} σ :=
  NatIso.ofComponents
    (fun M ↦
      { hom := ConcreteCategory.ofHom
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        inv := ConcreteCategory.ofHom
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl })
    (fun {X Y} f ↦ by ext x; rfl)

@[simp]
theorem uliftRestrictScalarsIsoOfUniverses_hom_app {A B : Type u} [Ring A] [Ring B]
    (σ : A →+* B) (M : ModuleCat.{v} B)
    (x : (ModuleCat.restrictScalars.{v} σ ⋙ ModuleCat.uliftFunctor.{v', v} A).obj M) :
    (uliftRestrictScalarsIsoOfUniverses.{u, v, v'} σ).hom.app M x = x := rfl

@[simp]
theorem uliftRestrictScalarsIsoOfUniverses_inv_app {A B : Type u} [Ring A] [Ring B]
    (σ : A →+* B) (M : ModuleCat.{v} B)
    (x : (ModuleCat.uliftFunctor.{v', v} B ⋙ ModuleCat.restrictScalars.{max v v'} σ).obj M) :
    (uliftRestrictScalarsIsoOfUniverses.{u, v, v'} σ).inv.app M x = x := rfl

/-- Universe-lifted restriction of scalars commutes with `uliftFunctor`. -/
def uliftRestrictScalarsIso {A B : Type u} [CommRing A] [CommRing B] (σ : A →+* B) :
    ModuleCat.restrictScalars.{u} σ ⋙ ModuleCat.uliftFunctor.{u + 1, u} A ≅
      ModuleCat.uliftFunctor.{u + 1, u} B ⋙ ModuleCat.restrictScalars.{u + 1} σ :=
  uliftRestrictScalarsIsoOfUniverses.{u, u, u + 1} σ

/-- `uliftRestrictScalarsIso` acts as the identity on the underlying `ULift`
carrier. -/
theorem uliftRestrictScalarsIso_hom_app {A B : Type u} [CommRing A] [CommRing B]
    (σ : A →+* B) (M : ModuleCat.{u} B)
    (x : (ModuleCat.restrictScalars.{u} σ ⋙
        ModuleCat.uliftFunctor.{u + 1, u} A).obj M) :
    (uliftRestrictScalarsIso σ).hom.app M x = x :=
  rfl


end ModuleCat
