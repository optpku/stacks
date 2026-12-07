module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.OuterProjection.Basic

/-!
# Computations for the outer projection of an iterated categorical pullback

This leaf exposes the cospan-transformation, projection-isomorphism, object, and morphism formulas
of `OuterProjection.ofIso`.
-/

@[expose] public section

open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]
variable {D : Type u₄} [Category.{v₄} D]
variable {E : Type u₅} [Category.{v₅} E]
variable {F : Type u₆} [Category.{v₆} F]

namespace Limits.CategoricalPullback

variable (AB : A ⥤ B) (ED : E ⥤ D)
variable {CB : C ⥤ B} {CD : C ⥤ D} {BF : B ⥤ F} {DF : D ⥤ F}

namespace OuterProjection

namespace transform

/-- The left leg of the outer-projection cospan transformation is the inner first
projection. -/
@[simp] theorem left (comm : CB ⋙ BF ≅ CD ⋙ DF) :
    (transform AB ED comm).left = π₁ AB CB := rfl

/-- The base leg of the outer-projection cospan transformation is `DF`. -/
@[simp] theorem base (comm : CB ⋙ BF ≅ CD ⋙ DF) :
    (transform AB ED comm).base = DF := rfl

/-- The right leg of the outer-projection cospan transformation is the identity of `E`. -/
@[simp] theorem right (comm : CB ⋙ BF ≅ CD ⋙ DF) :
    (transform AB ED comm).right = 𝟭 E := rfl

/-- The left comparison cell of the outer-projection cospan transformation is
`transform.leftIso`. -/
@[simp] theorem squareLeft.iso (comm : CB ⋙ BF ≅ CD ⋙ DF) :
    (transform AB ED comm).squareLeft.iso = leftIso AB comm := rfl

/-- The right comparison cell of the outer-projection cospan transformation is the inverse
left unitor of `ED ⋙ DF`. -/
@[simp] theorem squareRight.iso (comm : CB ⋙ BF ≅ CD ⋙ DF) :
    (transform AB ED comm).squareRight.iso =
      (Functor.leftUnitor (ED ⋙ DF)).symm := rfl

end transform

namespace ofIso

/-- The forward component of the first-projection comparison for the generalized outer
projection is the identity. -/
@[simp] theorem fstIso.hom.app (comm : CB ⋙ BF ≅ CD ⋙ DF)
    (x : ((π₂ AB CB) ⋙ CD) ⊡ ED) :
    (fstIso AB ED comm).hom.app x = 𝟙 _ := rfl

/-- The inverse component of the first-projection comparison for the generalized outer
projection is the identity. -/
@[simp] theorem fstIso.inv.app (comm : CB ⋙ BF ≅ CD ⋙ DF)
    (x : ((π₂ AB CB) ⋙ CD) ⊡ ED) :
    (fstIso AB ED comm).inv.app x = 𝟙 _ := rfl

/-- The forward component of the second-projection comparison for the generalized outer
projection is the right-unitor component of the source's second projection. -/
@[simp] theorem sndIso.hom.app (comm : CB ⋙ BF ≅ CD ⋙ DF)
    (x : ((π₂ AB CB) ⋙ CD) ⊡ ED) :
    (sndIso AB ED comm).hom.app x =
      (Functor.rightUnitor (π₂ ((π₂ AB CB) ⋙ CD) ED)).hom.app x := by
  change (mapSndIso (transform AB ED comm)).hom.app x ≫
    (Functor.rightUnitor (π₂ ((π₂ AB CB) ⋙ CD) ED)).hom.app x = _
  rw [mapSndIso.hom.app]
  exact Category.id_comp _

/-- The inverse component of the second-projection comparison for the generalized outer
projection is the inverse right-unitor component of the source's second projection. -/
@[simp] theorem sndIso.inv.app (comm : CB ⋙ BF ≅ CD ⋙ DF)
    (x : ((π₂ AB CB) ⋙ CD) ⊡ ED) :
    (sndIso AB ED comm).inv.app x =
      (Functor.rightUnitor (π₂ ((π₂ AB CB) ⋙ CD) ED)).inv.app x := by
  change (Functor.rightUnitor (π₂ ((π₂ AB CB) ⋙ CD) ED)).inv.app x ≫
    (mapSndIso (transform AB ED comm)).inv.app x = _
  rw [mapSndIso.inv.app]
  exact Category.comp_id _

/-- The first object selected by the generalized outer projection is the inner pullback's first
object. -/
@[simp] theorem obj.fst (comm : CB ⋙ BF ≅ CD ⋙ DF)
    (x : ((π₂ AB CB) ⋙ CD) ⊡ ED) :
    ((ofIso AB ED comm).obj x).fst = x.fst.fst := by
  rfl

/-- The second object selected by the generalized outer projection is the outer pullback's
second object. -/
@[simp] theorem obj.snd (comm : CB ⋙ BF ≅ CD ⋙ DF)
    (x : ((π₂ AB CB) ⋙ CD) ⊡ ED) :
    ((ofIso AB ED comm).obj x).snd = x.snd := by
  rfl

/-- The structural isomorphism of the generalized outer projection is the composite along the
inner pullback, the comparison cell, and the outer pullback. -/
@[simp] theorem obj.iso (comm : CB ⋙ BF ≅ CD ⋙ DF)
    (x : ((π₂ AB CB) ⋙ CD) ⊡ ED) :
    ((ofIso AB ED comm).obj x).iso =
      BF.mapIso x.fst.iso ≪≫ comm.app x.fst.snd ≪≫ DF.mapIso x.iso := by
  change ((map (transform AB ED comm)).obj x).iso = _
  rw [map.obj.iso]
  apply Iso.ext
  change
    ((transform AB ED comm).squareLeft.iso.inv.app x.fst ≫
      (transform AB ED comm).base.map x.iso.hom ≫
      (transform AB ED comm).squareRight.iso.hom.app x.snd) = _
  change
    ((transform.leftIso AB comm).inv.app x.fst ≫
      DF.map x.iso.hom ≫
      (Functor.leftUnitor (ED ⋙ DF)).inv.app x.snd) = _
  simp [transform.leftIso]
  simp [Functor.comp]
  change BF.map x.fst.iso.hom ≫ comm.hom.app x.fst.snd ≫ DF.map x.iso.hom = _
  rfl

/-- On morphisms, the generalized outer projection retains the inner first component. -/
@[simp] theorem map.fst (comm : CB ⋙ BF ≅ CD ⋙ DF)
    {x y : ((π₂ AB CB) ⋙ CD) ⊡ ED} (f : x ⟶ y) :
    ((ofIso AB ED comm).map f).fst = f.fst.fst := by
  rfl

/-- On morphisms, the generalized outer projection retains the outer second component. -/
@[simp] theorem map.snd (comm : CB ⋙ BF ≅ CD ⋙ DF)
    {x y : ((π₂ AB CB) ⋙ CD) ⊡ ED} (f : x ⟶ y) :
    ((ofIso AB ED comm).map f).snd = f.snd := by
  rfl

end ofIso

end OuterProjection

end Limits.CategoricalPullback

end CategoryTheory
