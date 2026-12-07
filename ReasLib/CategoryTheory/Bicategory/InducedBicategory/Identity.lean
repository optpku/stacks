module

public import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# The identity embedding into an induced bicategory

This leaf supplies the canonical strict pseudofunctor from a bicategory to
the induced bicategory on its own object type and identity object map.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Bicategory

universe w v u

namespace Bicategory.InducedBicategory

/-- The canonical strict pseudofunctor from a bicategory to the induced
bicategory on its identity object map.

It wraps each ambient 1-morphism and 2-morphism in the induced-bicategory
representative, without changing its mathematical content. -/
def toInduced (C : Type u) [Bicategory.{w, v} C] :
    StrictPseudofunctor C (InducedBicategory C id) :=
  StrictPseudofunctor.mk' {
    obj := fun X ↦ X
    map := fun f ↦ mkHom f
    map₂ := fun η ↦ mkHom₂ η
    map₂_id := by intros; rfl
    map₂_comp := by intros; rfl
    map_id := by intros; rfl
    map_comp := by intros; rfl
    map₂_whisker_left := by
      intro a b c f g g' η
      apply hom₂_ext
      change f ◁ η = 𝟙 _ ≫ (f ◁ η) ≫ 𝟙 _
      simp
    map₂_whisker_right := by
      intro a b c f f' η g
      apply hom₂_ext
      change η ▷ g = 𝟙 _ ≫ (η ▷ g) ≫ 𝟙 _
      simp
    map₂_left_unitor := by
      intro a b f
      apply hom₂_ext
      change (λ_ f).hom = 𝟙 _ ≫ (λ_ f).hom
      simp
    map₂_right_unitor := by
      intro a b f
      apply hom₂_ext
      change (ρ_ f).hom = 𝟙 _ ≫ (ρ_ f).hom
      simp
    map₂_associator := by
      intro a b c d f g h
      apply hom₂_ext
      change (α_ f g h).hom = 𝟙 _ ≫ (α_ f g h).hom ≫ 𝟙 _
      simp }


/-- The identity embedding retains each object. -/
@[simp]
theorem toInduced_obj (C : Type u) [Bicategory.{w, v} C] (X : C) :
    (toInduced C).obj X = X := rfl

/-- The identity embedding retains the ambient representative of each
1-morphism. -/
@[simp]
theorem toInduced_map_hom (C : Type u) [Bicategory.{w, v} C]
    {X Y : C} (f : X ⟶ Y) :
    ((toInduced C).map f).hom = f := rfl

/-- The identity embedding retains the ambient representative of each
2-morphism. -/
@[simp]
theorem toInduced_map₂_hom (C : Type u) [Bicategory.{w, v} C]
    {X Y : C} {f g : X ⟶ Y} (η : f ⟶ g) :
    ((toInduced C).map₂ η).hom = η := rfl

end Bicategory.InducedBicategory

end CategoryTheory
