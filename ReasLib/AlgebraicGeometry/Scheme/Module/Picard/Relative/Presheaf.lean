module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Raw relative Picard presheaves

The raw classes are `Pic(T ×ₛ X)`. This file retains the existing
type-valued public owner and its pullback maps. The group-valued enhancement
remains owned by `Relative.Group`. No geometric hypotheses on `X → S` are needed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

/-- The presheaf on `S`-schemes sending `T` to the Picard group of `T ×ₛ X`. -/
noncomputable def presheaf {S : Scheme.{u}} (X : Over S) :
    (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := (T.unop ⊗ X).left.PicardGroup
  map g := TypeCat.ofHom (Scheme.Hom.picardPullback ((g.unop ▷ X).left))
  map_id := by
    intro T
    ext L
    change Scheme.Hom.picardPullback _ L = L
    simp; rfl
  map_comp := by
    intro T U V f g
    ext L
    change Scheme.Hom.picardPullback _ L =
      Scheme.Hom.picardPullback _ (Scheme.Hom.picardPullback _ L)
    rw [← Scheme.Hom.picardPullback_comp_apply]
    congr 2
    exact congrArg (fun h : V.unop ⊗ X ⟶ T.unop ⊗ X ↦ h.left)
      (MonoidalCategory.comp_whiskerRight g.unop f.unop X)

/-- Evaluation of the relative Picard presheaf at an `S`-scheme `T`. -/
theorem presheaf_obj {S : Scheme.{u}} (X T : Over S) :
    (presheaf X).obj (op T) = (T ⊗ X).left.PicardGroup := rfl

/-- Raw Picard pullback, on individual classes. -/
@[simp]
theorem presheaf_map_apply {S : Scheme.{u}} (X : Over S)
    {T U : (Over S)ᵒᵖ} (g : T ⟶ U) (L : (presheaf X).obj T) :
    (presheaf X).map g L =
      Scheme.Hom.picardPullback ((g.unop ▷ X).left) L := rfl

end AlgebraicGeometry.RelativePicard
