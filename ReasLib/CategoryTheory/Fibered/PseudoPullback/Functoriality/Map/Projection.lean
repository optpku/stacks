module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.ObjectComputations
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.MorphismComputations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection comparisons for explicit pseudo-pullback maps

This leaf owns the first- and second-projection comparison isomorphisms of the explicit map of
based pseudo-pullbacks, together with their objectwise, naturality, and verticality formulas.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open BasedNatIso
open Functor.IsHomLift
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback
open scoped Bicategory BasedFunctor

universe u v
universe uX₁ vX₁ uY₁ vY₁ uS₁ vS₁
universe uX₂ vX₂ uY₂ vY₂ uS₂ vS₂

namespace CategoryTheory

open Bicategory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]
namespace PseudoPullback

noncomputable section

variable {X₁ : BasedCategory.{vX₁, uX₁} C}
variable {Y₁ : BasedCategory.{vY₁, uY₁} C}
variable {S₁ : BasedCategory.{vS₁, uS₁} C}
variable {X₂ : BasedCategory.{vX₂, uX₂} C}
variable {Y₂ : BasedCategory.{vY₂, uY₂} C}
variable {S₂ : BasedCategory.{vS₂, uS₂} C}
variable {F₁ : X₁ ⥤ᵇ S₁} {G₁ : Y₁ ⥤ᵇ S₁}
variable {F₂ : X₂ ⥤ᵇ S₂} {G₂ : Y₂ ⥤ᵇ S₂}

/-- Projecting an explicit pseudo-pullback map to the left recovers the left component of the
cospan transformation. -/
theorem map.fstCommutes
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂) :
    map ψ ⋙ fst F₂ G₂ = fst F₁ G₁ ⋙ ψ.left := by
  rfl
/- Both sides have definitionally equal object and morphism components, and their remaining
fields are proof-valued. -/

/-- Projecting an explicit pseudo-pullback map to the right recovers the right component of the
cospan transformation. -/
theorem map.sndCommutes
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂) :
    map ψ ⋙ snd F₂ G₂ = snd F₁ G₁ ⋙ ψ.right := by
  rfl
/- As for `map.fstCommutes`, the right object and morphism components agree definitionally. -/

/-- The objectwise first-projection comparison for an induced pseudo-pullback map. Both sides
have the same explicit first component, so the comparison is the identity isomorphism. -/
def map.fstComponent
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    (map ψ ⋙ fst F₂ G₂).obj P ≅ (fst F₁ G₁ ⋙ ψ.left).obj P :=
  Iso.refl _

/-- The objectwise first-projection comparisons are natural in pseudo-pullback morphisms. -/
theorem map.fstComponent.naturality
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    {P Q : (PseudoPullback F₁ G₁).obj} (φ : P ⟶ Q) :
    (map ψ ⋙ fst F₂ G₂).map φ ≫ (map.fstComponent ψ Q).hom =
      (map.fstComponent ψ P).hom ≫ (fst F₁ G₁ ⋙ ψ.left).map φ := by
  change ψ.left.map (fstMap φ) ≫ 𝟙 _ = 𝟙 _ ≫ ψ.left.map (fstMap φ)
  simp only [Category.comp_id, Category.id_comp]

/-- The inverse first-projection comparison is natural in the reverse orientation. -/
@[reassoc]
theorem map.fstComponent.invNaturality
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    {P Q : (PseudoPullback F₁ G₁).obj} (φ : P ⟶ Q) :
    (map.fstComponent ψ P).inv ≫ (map ψ ⋙ fst F₂ G₂).map φ =
      (fst F₁ G₁ ⋙ ψ.left).map φ ≫ (map.fstComponent ψ Q).inv := by
  change 𝟙 _ ≫ ψ.left.map (fstMap φ) = ψ.left.map (fstMap φ) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

/-- Every forward first-projection comparison component is vertical over the identity common
base map. -/
theorem map.fstComponent.isHomLift
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    X₂.p.IsHomLift (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
      (map.fstComponent ψ P).hom := by
  change X₂.p.IsHomLift (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
    (𝟙 ((fst F₁ G₁ ⋙ ψ.left).obj P))
  infer_instance

/-- Every inverse first-projection comparison component is vertical over the identity common
base map. -/
theorem map.fstComponent.inv.isHomLift
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    X₂.p.IsHomLift (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
      (map.fstComponent ψ P).inv := by
  exact map.fstComponent.isHomLift ψ P

/-- Componentwise isomorphism by which an induced pseudo-pullback map commutes with the first
projection. Its non-`Prop` components are identities. -/
@[stacks 0040 "first projection comparison for a map of explicit pseudo-pullbacks"]
def map.fstIso
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂) :
    map ψ ⋙ fst F₂ G₂ ≅ fst F₁ G₁ ⋙ ψ.left :=
  BasedNatIso.ofComponents
    (map.fstComponent ψ)
    (fun φ ↦ map.fstComponent.naturality ψ φ)
    (map.fstComponent.isHomLift ψ)

/-- The forward component of the first-projection comparison is the identity. -/
@[simp] theorem map.fstIso.hom.app
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    (map.fstIso ψ).hom.toNatTrans.app P =
      (map.fstComponent ψ P).hom := by
  rfl

/-- The inverse component of the first-projection comparison is the identity. -/
@[simp] theorem map.fstIso.inv.app
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    (map.fstIso ψ).inv.toNatTrans.app P =
      (map.fstComponent ψ P).inv := by
  rfl

/-- Every forward component of the packaged first-projection comparison is vertical over the
identity common base map. -/
theorem map.fstIso.hom.app.isHomLift
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    X₂.p.IsHomLift
      (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
      ((map.fstIso ψ).hom.toNatTrans.app P) := by
  exact map.fstComponent.isHomLift ψ P

/-- Every inverse component of the packaged first-projection comparison is vertical over the
identity common base map. -/
theorem map.fstIso.inv.app.isHomLift
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    X₂.p.IsHomLift
      (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
      ((map.fstIso ψ).inv.toNatTrans.app P) := by
  exact map.fstComponent.inv.isHomLift ψ P

/-- The objectwise second-projection comparison for an induced pseudo-pullback map. Both sides
have the same explicit second component, so the comparison is the identity isomorphism. -/
def map.sndComponent
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    (map ψ ⋙ snd F₂ G₂).obj P ≅ (snd F₁ G₁ ⋙ ψ.right).obj P :=
  Iso.refl _

/-- The objectwise second-projection comparisons are natural in pseudo-pullback morphisms. -/
theorem map.sndComponent.naturality
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    {P Q : (PseudoPullback F₁ G₁).obj} (φ : P ⟶ Q) :
    (map ψ ⋙ snd F₂ G₂).map φ ≫ (map.sndComponent ψ Q).hom =
      (map.sndComponent ψ P).hom ≫ (snd F₁ G₁ ⋙ ψ.right).map φ := by
  change ψ.right.map (sndMap φ) ≫ 𝟙 _ = 𝟙 _ ≫ ψ.right.map (sndMap φ)
  simp only [Category.comp_id, Category.id_comp]

/-- The inverse second-projection comparison is natural in the reverse orientation. -/
@[reassoc]
theorem map.sndComponent.invNaturality
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    {P Q : (PseudoPullback F₁ G₁).obj} (φ : P ⟶ Q) :
    (map.sndComponent ψ P).inv ≫ (map ψ ⋙ snd F₂ G₂).map φ =
      (snd F₁ G₁ ⋙ ψ.right).map φ ≫ (map.sndComponent ψ Q).inv := by
  change 𝟙 _ ≫ ψ.right.map (sndMap φ) = ψ.right.map (sndMap φ) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

/-- Every forward second-projection comparison component is vertical over the identity common
base map. -/
theorem map.sndComponent.isHomLift
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    Y₂.p.IsHomLift (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
      (map.sndComponent ψ P).hom := by
  change Y₂.p.IsHomLift (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
    (𝟙 ((snd F₁ G₁ ⋙ ψ.right).obj P))
  infer_instance

/-- Every inverse second-projection comparison component is vertical over the identity common
base map. -/
theorem map.sndComponent.inv.isHomLift
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    Y₂.p.IsHomLift (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
      (map.sndComponent ψ P).inv := by
  exact map.sndComponent.isHomLift ψ P

/-- Componentwise isomorphism by which an induced pseudo-pullback map commutes with the second
projection. Its non-`Prop` components are identities. -/
@[stacks 0040 "second projection comparison for a map of explicit pseudo-pullbacks"]
def map.sndIso
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂) :
    map ψ ⋙ snd F₂ G₂ ≅ snd F₁ G₁ ⋙ ψ.right :=
  BasedNatIso.ofComponents
    (map.sndComponent ψ)
    (fun φ ↦ map.sndComponent.naturality ψ φ)
    (map.sndComponent.isHomLift ψ)

/-- The forward component of the second-projection comparison is the identity. -/
@[simp] theorem map.sndIso.hom.app
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    (map.sndIso ψ).hom.toNatTrans.app P =
      (map.sndComponent ψ P).hom := by
  rfl

/-- The inverse component of the second-projection comparison is the identity. -/
@[simp] theorem map.sndIso.inv.app
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    (map.sndIso ψ).inv.toNatTrans.app P =
      (map.sndComponent ψ P).inv := by
  rfl

/-- Every forward component of the packaged second-projection comparison is vertical over the
identity common base map. -/
theorem map.sndIso.hom.app.isHomLift
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    Y₂.p.IsHomLift
      (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
      ((map.sndIso ψ).hom.toNatTrans.app P) := by
  exact map.sndComponent.isHomLift ψ P

/-- Every inverse component of the packaged second-projection comparison is vertical over the
identity common base map. -/
theorem map.sndIso.inv.app.isHomLift
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂)
    (P : (PseudoPullback F₁ G₁).obj) :
    Y₂.p.IsHomLift
      (𝟙 ((PseudoPullback F₁ G₁).p.obj P))
      ((map.sndIso ψ).inv.toNatTrans.app P) := by
  exact map.sndComponent.inv.isHomLift ψ P

end

end PseudoPullback

end BasedCategory

end CategoryTheory
