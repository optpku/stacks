module

public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo.ChangeLegs.Pseudofunctor.Basic

/-!
# Computations for changing pseudo comma legs

This leaf exposes the public computation interface of
`PseudoComma.changeLegs`. It keeps downstream arguments on the explicit
object, morphism, cell, and endpoint-comparison data without unfolding the
private pseudofunctor assembly.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe wA vA uA wB vB uB wC vC uC
universe wX vX uX wY vY uY

namespace CategoryTheory

open Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

namespace PseudoComma

variable {F F' : A ⥤ᵖ C} {G G' : B ⥤ᵖ C}

/-- The object action of `changeLegs` is its explicit changed-leg object. -/
@[simp]
theorem changeLegs.obj.action
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    (S : PseudoComma F G) :
    (changeLegs α β).obj S = changeLegs.obj α β S := rfl

/-- The morphism action of `changeLegs` is its explicit changed-leg morphism. -/
@[simp]
theorem changeLegs.map.action
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    {S T : PseudoComma F G} (u : S ⟶ T) :
    (changeLegs α β).map u = changeLegs.map α β u := rfl

/-- The `2`-morphism action of `changeLegs` is its explicit changed-leg cell. -/
@[simp]
theorem changeLegs.map₂.action
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    {S T : PseudoComma F G} {u v : S ⟶ T} (η : u ⟶ v) :
    (changeLegs α β).map₂ η = changeLegs.map₂ α β η := rfl

/-- The identity comparison of `changeLegs` is the changed-leg identity
comparison. -/
@[simp]
theorem changeLegs.mapId.action
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    (S : PseudoComma F G) :
    (changeLegs α β).mapId S = changeLegs.mapId α β S := rfl

/-- The composition comparison of `changeLegs` is the changed-leg composition
comparison. -/
@[simp]
theorem changeLegs.mapComp.action
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    {S T U : PseudoComma F G} (u : S ⟶ T) (v : T ⟶ U) :
    (changeLegs α β).mapComp u v = changeLegs.mapComp α β u v := rfl

private theorem changeLegs_pseudofunctor_ext
    {X : Type uX} [Bicategory.{wX, vX} X]
    {Y : Type uY} [Bicategory.{wY, vY} Y]
    (P Q : X ⥤ᵖ Y)
    (hpre : P.toPrelaxFunctor = Q.toPrelaxFunctor)
    (hid : HEq P.mapId Q.mapId) (hcomp : HEq (@P.mapComp) (@Q.mapComp)) : P = Q := by
  cases P
  cases Q
  cases hpre
  cases hid
  cases hcomp
  rfl

/-- Changing pseudo comma legs commutes strictly with the left endpoint
projection. -/
theorem changeLegs.fst
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G') :
    (changeLegs α β).comp (fst F' G') = fst F G := by
  apply changeLegs_pseudofunctor_ext
  · rfl
  · apply heq_of_eq
    funext S
    apply Iso.ext
    change 𝟙 (𝟙 (ColaxComma.left S)) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) =
      (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp
  · apply heq_of_eq
    funext S T U u v
    apply Iso.ext
    change 𝟙 (PseudoComma.left u ≫ PseudoComma.left v) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) =
      (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp

/-- Changing pseudo comma legs commutes strictly with the right endpoint
projection. -/
theorem changeLegs.snd
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G') :
    (changeLegs α β).comp (snd F' G') = snd F G := by
  apply changeLegs_pseudofunctor_ext
  · rfl
  · apply heq_of_eq
    funext S
    apply Iso.ext
    change 𝟙 (𝟙 (ColaxComma.right S)) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) =
      (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp
  · apply heq_of_eq
    funext S T U u v
    apply Iso.ext
    change 𝟙 (PseudoComma.right u ≫ PseudoComma.right v) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) =
      (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp

/-- The forward identity comparison of changing pseudo comma legs is identity
on the left endpoint. -/
@[simp]
theorem changeLegs.mapId.hom.left
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    (S : PseudoComma F G) :
    left₂ (F := F') (G := G') (changeLegs.mapId α β S).hom =
      𝟙 (𝟙 (ColaxComma.left S)) := by
  rfl

/-- The forward identity comparison of changing pseudo comma legs is identity
on the right endpoint. -/
@[simp]
theorem changeLegs.mapId.hom.right
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    (S : PseudoComma F G) :
    right₂ (F := F') (G := G') (changeLegs.mapId α β S).hom =
      𝟙 (𝟙 (ColaxComma.right S)) := by
  rfl

/-- The inverse identity comparison of changing pseudo comma legs is identity
on the left endpoint. -/
@[simp]
theorem changeLegs.mapId.inv.left
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    (S : PseudoComma F G) :
    left₂ (F := F') (G := G') (changeLegs.mapId α β S).inv =
      𝟙 (𝟙 (ColaxComma.left S)) := by
  rfl

/-- The inverse identity comparison of changing pseudo comma legs is identity
on the right endpoint. -/
@[simp]
theorem changeLegs.mapId.inv.right
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    (S : PseudoComma F G) :
    right₂ (F := F') (G := G') (changeLegs.mapId α β S).inv =
      𝟙 (𝟙 (ColaxComma.right S)) := by
  rfl

/-- The forward composition comparison of changing pseudo comma legs is
identity on the left endpoint. -/
@[simp]
theorem changeLegs.mapComp.hom.left
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    {S T U : PseudoComma F G} (u : S ⟶ T) (v : T ⟶ U) :
    left₂ (F := F') (G := G') (changeLegs.mapComp α β u v).hom =
      𝟙 (left (F := F) (G := G) u ≫ left (F := F) (G := G) v) := by
  rfl

/-- The forward composition comparison of changing pseudo comma legs is
identity on the right endpoint. -/
@[simp]
theorem changeLegs.mapComp.hom.right
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    {S T U : PseudoComma F G} (u : S ⟶ T) (v : T ⟶ U) :
    right₂ (F := F') (G := G') (changeLegs.mapComp α β u v).hom =
      𝟙 (right (F := F) (G := G) u ≫ right (F := F) (G := G) v) := by
  rfl

/-- The inverse composition comparison of changing pseudo comma legs is
identity on the left endpoint. -/
@[simp]
theorem changeLegs.mapComp.inv.left
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    {S T U : PseudoComma F G} (u : S ⟶ T) (v : T ⟶ U) :
    left₂ (F := F') (G := G') (changeLegs.mapComp α β u v).inv =
      𝟙 (left (F := F) (G := G) u ≫ left (F := F) (G := G) v) := by
  rfl

/-- The inverse composition comparison of changing pseudo comma legs is
identity on the right endpoint. -/
@[simp]
theorem changeLegs.mapComp.inv.right
    (α : Pseudofunctor.StrongTrans F' F)
    (β : Pseudofunctor.StrongTrans G G')
    {S T U : PseudoComma F G} (u : S ⟶ T) (v : T ⟶ U) :
    right₂ (F := F') (G := G') (changeLegs.mapComp α β u v).inv =
      𝟙 (right (F := F) (G := G) u ≫ right (F := F) (G := G) v) := by
  rfl

end PseudoComma

end Bicategory

end CategoryTheory
