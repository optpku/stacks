module

public import ReasLib.CategoryTheory.Shift.ShiftedHom.AddCommGrp
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial shifted Hom groups

This leaf packages the additive shifted Hom construction in its two categorical variables.  The
source variable is presented on the opposite category, so the resulting bifunctor has ordinary
covariant map direction in both slots.  The definitions are independent of derived categories;
derived `Ext` APIs should use these owners instead of rebuilding the same functors locally.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.ShiftedHom.AddCommGrp

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The shifted Hom group is covariant in its target variable. -/
@[stacks 0G1X, stacks 0G1Y, stacks 0G1Z, stacks 0G20]
def targetFunctor (X : C) (n : ℤ) : C ⥤ AddCommGrpCat.{v} where
  obj Y := ShiftedHom.addCommGrp X Y n
  map f := ShiftedHom.postcomp X f n
  map_id := by
    intro Y
    apply AddCommGrpCat.ext
    intro α
    change α ≫ (shiftFunctor C n).map (𝟙 Y) = α
    simp
  map_comp := by
    intro Y Z W f g
    apply AddCommGrpCat.ext
    intro α
    change α ≫ (shiftFunctor C n).map (f ≫ g) =
      (α ≫ (shiftFunctor C n).map f) ≫ (shiftFunctor C n).map g
    simp [Category.assoc]

/-- Evaluation of the target-variable shifted Hom functor on objects. -/
@[simp, stacks 0G1X, stacks 0G1Y, stacks 0G1Z, stacks 0G20]
theorem targetFunctor_obj (X Y : C) (n : ℤ) :
    (targetFunctor X n).obj Y = ShiftedHom.addCommGrp X Y n := rfl

/-- Evaluation of the target-variable shifted Hom functor on morphisms. -/
@[simp, stacks 0G1X, stacks 0G1Y, stacks 0G1Z, stacks 0G20]
theorem targetFunctor_map {X Y Z : C} (n : ℤ) (f : Y ⟶ Z) :
    (targetFunctor X n).map f = ShiftedHom.postcomp X f n := rfl

/-- Identity computation for target-variable shifted Hom groups. -/
@[simp, stacks 0G1X, stacks 0G1Y, stacks 0G1Z, stacks 0G20]
theorem targetFunctor_map_id (X Y : C) (n : ℤ) :
    ShiftedHom.postcomp X (𝟙 Y) n = 𝟙 (ShiftedHom.addCommGrp X Y n) := by
  exact (targetFunctor X n).map_id Y

/-- Composition computation for target-variable shifted Hom groups. -/
@[simp, stacks 0G1X, stacks 0G1Y, stacks 0G1Z, stacks 0G20]
theorem targetFunctor_map_comp {X Y Z W : C} (n : ℤ) (f : Y ⟶ Z) (g : Z ⟶ W) :
    ShiftedHom.postcomp X (f ≫ g) n =
      ShiftedHom.postcomp X f n ≫ ShiftedHom.postcomp X g n := by
  exact (targetFunctor X n).map_comp f g

/-- The shifted Hom group is contravariant in its source variable. -/
@[stacks 0G1X, stacks 0G1Z]
def sourceFunctor (Y : C) (n : ℤ) : Cᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj X := ShiftedHom.addCommGrp X.unop Y n
  map f := ShiftedHom.precomp f.unop Y n
  map_id := by
    intro X
    apply AddCommGrpCat.ext
    intro α
    change 𝟙 X.unop ≫ α = α
    simp
  map_comp := by
    intro X X' X'' f g
    apply AddCommGrpCat.ext
    intro α
    change (g.unop ≫ f.unop) ≫ α = g.unop ≫ (f.unop ≫ α)
    exact Category.assoc _ _ _

/-- Evaluation of the source-variable shifted Hom functor on objects. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem sourceFunctor_obj (Y : C) (n : ℤ) (X : Cᵒᵖ) :
    (sourceFunctor Y n).obj X = ShiftedHom.addCommGrp X.unop Y n := rfl

/-- Evaluation of the source-variable shifted Hom functor on morphisms. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem sourceFunctor_map (Y : C) (n : ℤ) {X X' : Cᵒᵖ} (f : X ⟶ X') :
    (sourceFunctor Y n).map f = ShiftedHom.precomp f.unop Y n := rfl

/-- Identity computation for source-variable shifted Hom groups. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem sourceFunctor_map_id (X Y : C) (n : ℤ) :
    ShiftedHom.precomp (𝟙 X) Y n = 𝟙 (ShiftedHom.addCommGrp X Y n) := by
  exact (sourceFunctor Y n).map_id (Opposite.op X)

/-- Composition computation for source-variable shifted Hom groups. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem sourceFunctor_map_comp {X Y Z : C} (n : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    ShiftedHom.precomp (f ≫ g) Z n =
      ShiftedHom.precomp g Z n ≫ ShiftedHom.precomp f Z n := by
  exact (sourceFunctor Z n).map_comp g.op f.op

/-- The shifted Hom bifunctor, with the source variable placed in the opposite category. -/
@[stacks 0G1X, stacks 0G1Y, stacks 0G1Z, stacks 0G20]
def bifunctor (n : ℤ) : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{v} where
  obj X := targetFunctor X.unop n
  map f := {
    app := fun Y => ShiftedHom.precomp f.unop Y n
    naturality := by
      intro Y Z g
      apply AddCommGrpCat.ext
      intro α
      change f.unop ≫ (α ≫ (shiftFunctor C n).map g) =
        (f.unop ≫ α) ≫ (shiftFunctor C n).map g
      exact (Category.assoc _ _ _).symm }
  map_id := by
    intro X
    apply NatTrans.ext
    funext Y
    exact sourceFunctor_map_id X.unop Y n
  map_comp := by
    intro X X' X'' f g
    apply NatTrans.ext
    funext Y
    exact (sourceFunctor Y n).map_comp f g

/-- Object computation for the shifted Hom bifunctor. -/
@[simp, stacks 0G1X, stacks 0G1Y, stacks 0G1Z, stacks 0G20]
theorem bifunctor_obj (n : ℤ) (X : Cᵒᵖ) :
    (bifunctor n).obj X = targetFunctor X.unop n := rfl

/-- Morphism computation for the shifted Hom bifunctor at a target object. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem bifunctor_map_app (n : ℤ) {X X' : Cᵒᵖ} (f : X ⟶ X') (Y : C) :
    ((bifunctor n).map f).app Y = ShiftedHom.precomp f.unop Y n := rfl

/-- Evaluation of both variables of the shifted Hom bifunctor. -/
@[simp, stacks 0G1X, stacks 0G1Y, stacks 0G1Z, stacks 0G20]
theorem bifunctor_obj_obj (n : ℤ) (X : Cᵒᵖ) (Y : C) :
    ((bifunctor n).obj X).obj Y = ShiftedHom.addCommGrp X.unop Y n := rfl

/-- The source action of the bifunctor is the canonical source-variable functor. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem bifunctor_map_app_source (n : ℤ) {X X' : Cᵒᵖ} (f : X ⟶ X') (Y : C) :
    ((bifunctor n).map f).app Y = (sourceFunctor Y n).map f := rfl

/-- Mixed naturality of shifted Hom in its source and target variables. -/
@[reassoc, stacks 0G1X, stacks 0G1Z]
theorem bifunctor_map_naturality (n : ℤ) {X X' : Cᵒᵖ} (f : X ⟶ X')
    {Y Z : C} (g : Y ⟶ Z) :
    ((bifunctor n).map f).app Y ≫ (targetFunctor X'.unop n).map g =
      (targetFunctor X.unop n).map g ≫ ((bifunctor n).map f).app Z := by
  exact (((bifunctor n).map f).naturality g).symm

/-- The elementary mixed square for precomposition and postcomposition. -/
@[reassoc, stacks 0G1X, stacks 0G1Z]
theorem precomp_postcomp {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℤ) :
    ShiftedHom.precomp f Y n ≫ ShiftedHom.postcomp X g n =
      ShiftedHom.postcomp X' g n ≫ ShiftedHom.precomp f Y' n := by
  apply AddCommGrpCat.ext
  intro α
  change (f ≫ α) ≫ (shiftFunctor C n).map g =
    f ≫ (α ≫ (shiftFunctor C n).map g)
  exact Category.assoc _ _ _

end CategoryTheory.ShiftedHom.AddCommGrp

end
