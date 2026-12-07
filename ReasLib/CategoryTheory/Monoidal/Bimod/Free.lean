module

public import ReasLib.CategoryTheory.Monoidal.Bimod.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Free modules over monoid objects

Tensoring with a monoid object constructs free right and left modules in an arbitrary monoidal
category.  Both orientations are exposed symmetrically, with explicit carrier, action, and map
formulas for downstream graded, differential graded, and sheaf-theoretic specializations.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

universe u v

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace RightModule

/-- The free right `A`-module on `X`, with carrier `X ⊗ A.X`. -/
@[stacks 0FSF "free right module object"]
def freeObj (A : Mon C) (X : C) : RightModule A where
  X := X ⊗ A.X
  actLeft := (λ_ (X ⊗ A.X)).hom
  actRight := (α_ X A.X A.X).hom ≫ (X ◁ μ)
  one_actLeft := by simp [Mon.trivial]
  left_assoc := by simp [Mon.trivial]
  actRight_one := by
    rw [associator_naturality_right_assoc]
    rw [← whiskerLeft_comp, MonObj.mul_one]
    monoidal
  right_assoc := by
    rw [associator_naturality_right_assoc]
    rw [← whiskerLeft_comp, MonObj.mul_assoc_flip]
    monoidal
  middle_assoc := by
    monoidal

/-- The morphism of free right `A`-modules induced by `f : X ⟶ Y`. -/
@[stacks 0FSF "map of free right modules"]
def freeMap (A : Mon C) {X Y : C} (f : X ⟶ Y) :
    freeObj A X ⟶ freeObj A Y where
  hom := f ▷ A.X
  left_act_hom := by simp [freeObj, Mon.trivial]
  right_act_hom := by simp [freeObj, whisker_exchange, Category.assoc]

/-- The free right-module functor over the monoid object `A`. -/
@[stacks 0FSF "free right module functor"]
def free (A : Mon C) : C ⥤ RightModule A where
  obj := freeObj A
  map := freeMap A
  map_id := by
    intro X
    apply Bimod.hom_ext
    change (𝟙 X) ▷ A.X = 𝟙 _
    simp
  map_comp := by
    intro X Y Z f g
    apply Bimod.hom_ext
    change (f ≫ g) ▷ A.X = (f ▷ A.X) ≫ (g ▷ A.X)
    simp

/-- The carrier of the free right module on `X` is `X ⊗ A.X`. -/
@[simp]
theorem free_obj_X (A : Mon C) (X : C) :
    ((free A).obj X).X = X ⊗ A.X := by rfl

/-- The trivial left action on a free right module is the left unitor. -/
@[simp]
theorem free_obj_actLeft (A : Mon C) (X : C) :
    ((free A).obj X).actLeft = (λ_ (X ⊗ A.X)).hom := by rfl

/-- The right action on a free right module is multiplication in its `A.X` factor. -/
@[simp]
theorem free_obj_actRight (A : Mon C) (X : C) :
    ((free A).obj X).actRight =
      (α_ X A.X A.X).hom ≫ (X ◁ μ) := by rfl

/-- The carrier map of the free right-module morphism induced by `f` is `f ▷ A.X`. -/
@[simp]
theorem free_map_hom (A : Mon C) {X Y : C} (f : X ⟶ Y) :
    ((free A).map f).hom = f ▷ A.X := by rfl

end RightModule

namespace LeftModule

/-- The free left `A`-module on `X`, with carrier `A.X ⊗ X`. -/
@[stacks 0FSF "free left module object"]
def freeObj (A : Mon C) (X : C) : LeftModule A where
  X := A.X ⊗ X
  actLeft := (α_ A.X A.X X).inv ≫ (μ ▷ X)
  actRight := (ρ_ (A.X ⊗ X)).hom
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc]
    rw [← comp_whiskerRight, MonObj.one_mul]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc]
    rw [← comp_whiskerRight, MonObj.mul_assoc]
    monoidal
  actRight_one := by simp [Mon.trivial]
  right_assoc := by
    change (A.X ⊗ X) ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ (A.X ⊗ X)).hom = _
    monoidal
  middle_assoc := by monoidal

/-- The morphism of free left `A`-modules induced by `f : X ⟶ Y`. -/
@[stacks 0FSF "map of free left modules"]
def freeMap (A : Mon C) {X Y : C} (f : X ⟶ Y) :
    freeObj A X ⟶ freeObj A Y where
  hom := A.X ◁ f
  left_act_hom := by
    simp only [freeObj, Category.assoc]
    rw [← whisker_exchange]
    rw [← associator_inv_naturality_right_assoc]
  right_act_hom := by
    simpa [freeObj, Mon.trivial] using
      (MonoidalCategory.rightUnitor_naturality (A.X ◁ f)).symm

/-- The free left-module functor over the monoid object `A`. -/
@[stacks 0FSF "free left module functor"]
def free (A : Mon C) : C ⥤ LeftModule A where
  obj := freeObj A
  map := freeMap A
  map_id := by
    intro X
    apply Bimod.hom_ext
    change A.X ◁ (𝟙 X) = 𝟙 _
    simp
  map_comp := by
    intro X Y Z f g
    apply Bimod.hom_ext
    change A.X ◁ (f ≫ g) = (A.X ◁ f) ≫ (A.X ◁ g)
    simp

/-- The carrier of the free left module on `X` is `A.X ⊗ X`. -/
@[simp]
theorem free_obj_X (A : Mon C) (X : C) :
    ((free A).obj X).X = A.X ⊗ X := by rfl

/-- The left action on a free left module is multiplication in its `A.X` factor. -/
@[simp]
theorem free_obj_actLeft (A : Mon C) (X : C) :
    ((free A).obj X).actLeft =
      (α_ A.X A.X X).inv ≫ (μ ▷ X) := by rfl

/-- The trivial right action on a free left module is the right unitor. -/
@[simp]
theorem free_obj_actRight (A : Mon C) (X : C) :
    ((free A).obj X).actRight = (ρ_ (A.X ⊗ X)).hom := by rfl

/-- The carrier map of the free left-module morphism induced by `f` is `A.X ◁ f`. -/
@[simp]
theorem free_map_hom (A : Mon C) {X Y : C} (f : X ⟶ Y) :
    ((free A).map f).hom = A.X ◁ f := by rfl

end LeftModule

-- All carriers, actions, maps, coherence laws, and functor laws are proved explicitly.

end CategoryTheory.Bimod

end
