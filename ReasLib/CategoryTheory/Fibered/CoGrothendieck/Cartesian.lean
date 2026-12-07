module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Cartesian factor maps in a groupoid-valued co-Grothendieck construction

The canonical lifted object and arrow are Mathlib's reindexing and identity-fibre
arrow. For any other arrow, the factor is the native Cartesian factor followed
by the inverse of its supplied fibre isomorphism.
-/

@[expose] public section

noncomputable section

universe u v uF vF

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite Functor
open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF})

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Including a fibre map and then taking the native lift recovers the
co-Grothendieck arrow with that fibre map. -/
theorem ι_map_cartesianLift {a b : ∫ᶜ F} (φ : a ⟶ b) :
    (ι F a.base).map φ.fiber ≫ cartesianLift b.fiber φ.base = φ := by
  apply Hom.ext _ _ (Category.id_comp _)
  simp [ι, F.mapComp_id_right_inv_app, Bicategory.Strict.rightUnitor_eqToIso,
    PrelaxFunctor.map₂_eqToHom]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem nativeFactor_fac {a b a' : ∫ᶜ F} (φ : a ⟶ b)
    (g : a'.base ⟶ a.base) (τ : a' ⟶ b)
    [hτ : (forget F).IsHomLift (g ≫ φ.base) τ] :
    homCartesianLift φ.base g τ ≫ cartesianLift b.fiber φ.base = τ := by
  apply Hom.ext _ _ (by simpa using IsHomLift.fac (forget F) (g ≫ φ.base) τ)
  simp [← Cat.Hom₂.comp_app]

variable [∀ U, IsGroupoid (F.obj U)]

/-- An arrow's fibre isomorphism, viewed in the total category over its original base.
Its inverse is the actual inverse in the supplied groupoid fibre. -/
def fiberIso {a b : ∫ᶜ F} (φ : a ⟶ b) :
    a ≅ domainCartesianLift b.fiber φ.base :=
  (ι F a.base).mapIso (asIso φ.fiber)

/-- The actual factor over `g`: first factor through the native Cartesian lift,
then use the inverse of the original arrow's fibre isomorphism. -/
def factorMap {a b a' : ∫ᶜ F} (φ : a ⟶ b) (g : a'.base ⟶ a.base)
    (τ : a' ⟶ b) (hτ : (forget F).IsHomLift (g ≫ φ.base) τ) : a' ⟶ a :=
  letI := hτ
  homCartesianLift φ.base g τ ≫ (fiberIso F φ).inv

/-- The displayed factor lies over the prescribed base arrow. -/
theorem factorMap_isHomLift {a b a' : ∫ᶜ F} (φ : a ⟶ b)
    (g : a'.base ⟶ a.base) (τ : a' ⟶ b)
    (hτ : (forget F).IsHomLift (g ≫ φ.base) τ) :
    (forget F).IsHomLift g (factorMap F φ g τ hτ) := by
  letI := hτ
  haveI : (forget F).IsHomLift (𝟙 a.base) (fiberIso F φ).hom := by
    apply IsHomLift.of_fac (forget F) _ _ rfl rfl
    simp [fiberIso]
  unfold factorMap
  exact IsHomLift.comp_lift_id_right (forget F) g _ _

/-- Composing the displayed factor with the original arrow recovers the input. -/
theorem factorMap_fac {a b a' : ∫ᶜ F} (φ : a ⟶ b)
    (g : a'.base ⟶ a.base) (τ : a' ⟶ b)
    (hτ : (forget F).IsHomLift (g ≫ φ.base) τ) :
    factorMap F φ g τ hτ ≫ φ = τ := by
  letI := hτ
  have hfac : (fiberIso F φ).hom ≫ cartesianLift b.fiber φ.base = φ :=
    ι_map_cartesianLift F φ
  unfold factorMap
  rw [Category.assoc]
  calc
    _ = homCartesianLift φ.base g τ ≫ (fiberIso F φ).inv ≫
        ((fiberIso F φ).hom ≫ cartesianLift b.fiber φ.base) :=
      congrArg (fun k ↦ homCartesianLift φ.base g τ ≫ (fiberIso F φ).inv ≫ k) hfac.symm
    _ = homCartesianLift φ.base g τ ≫ cartesianLift b.fiber φ.base := by
      rw [Iso.inv_hom_id_assoc]
    _ = τ := nativeFactor_fac F φ g τ

/-- The factor over a fixed base arrow is unique. -/
theorem factorMap_unique {a b a' : ∫ᶜ F} (φ : a ⟶ b)
    (g : a'.base ⟶ a.base) (τ : a' ⟶ b)
    (χ : a' ⟶ a) (hχbase : (forget F).IsHomLift g χ) (hχ : χ ≫ φ = τ)
    (hτ : (forget F).IsHomLift (g ≫ φ.base) τ) :
    χ = factorMap F φ g τ hτ := by
  letI := hτ
  letI := hχbase
  haveI : (forget F).IsHomLift (𝟙 a.base) (fiberIso F φ).hom := by
    apply IsHomLift.of_fac (forget F) _ _ rfl rfl
    simp [fiberIso]
  letI := isStronglyCartesian_homCartesianLift b.fiber φ.base
  have heq : χ ≫ (fiberIso F φ).hom = homCartesianLift φ.base g τ := by
    apply Functor.IsStronglyCartesian.ext (forget F) φ.base
      (cartesianLift b.fiber φ.base) g
    rw [Category.assoc, show (fiberIso F φ).hom ≫ cartesianLift b.fiber φ.base = φ from
      ι_map_cartesianLift F φ, hχ, nativeFactor_fac F φ g τ]
  unfold factorMap
  rw [← heq, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Every arrow is strongly Cartesian, with its actual factor as universal witness. -/
theorem arrowIsStronglyCartesian {a b : ∫ᶜ F} (φ : a ⟶ b) :
    (forget F).IsStronglyCartesian φ.base φ where
  toIsHomLift := IsHomLift.map (forget F) φ
  universal_property' := by
    intro a' g τ hτ
    exact ⟨factorMap F φ g τ hτ,
      ⟨factorMap_isHomLift F φ g τ hτ, factorMap_fac F φ g τ hτ⟩,
      fun χ hχ => factorMap_unique F φ g τ χ hχ.1 hχ.2 hτ⟩

/-- Every arrow is Cartesian using the same specified strong factor map. -/
theorem arrowIsCartesian {a b : ∫ᶜ F} (φ : a ⟶ b) :
    (forget F).IsCartesian ((forget F).map φ) φ := by
  letI : (forget F).IsStronglyCartesian φ.base φ := arrowIsStronglyCartesian F φ
  exact Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (forget F) φ.base φ

end CategoryTheory.Pseudofunctor.CoGrothendieck
