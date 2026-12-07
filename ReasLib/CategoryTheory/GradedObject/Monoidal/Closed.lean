module

public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed structure on graded objects

For a group-graded convolution category, the degree-`n` component of the internal Hom from `X`
to `Y` is the product `∏ i, (X i ⟶[C] Y (i + n))`.  This file constructs that object and the
tensor/internal-Hom adjunction explicitly.  It is independent of rings, sheaves, and complexes.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe w u v

namespace CategoryTheory.GradedObject.InternalHom

variable {I : Type w} [AddCommGroup I]

/-- The source degrees selected in graded currying add to the target degree. -/
theorem curryDegree (i n : I) : i + n = i + n := rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
variable [HasProductsOfShape I C]
variable [∀ X Y : GradedObject I C, GradedObject.HasTensor X Y]
variable [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [DecidableEq I] [HasInitial C]
variable [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
variable [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
variable [∀ X Y Z W : GradedObject I C, GradedObject.HasTensor₄ObjExt X Y Z W]

/-- The family whose product is the degree-`n` component of graded internal Hom. -/
noncomputable abbrev family (X Y : GradedObject I C) (n : I) : I → C :=
  fun i ↦ (ihom (X i)).obj (Y (i + n))

/-- The graded internal-Hom object, with all homogeneous source degrees retained by a product. -/
@[stacks 0FR6 "graded internal Hom object"]
noncomputable abbrev obj (X Y : GradedObject I C) : GradedObject I C :=
  fun n ↦ ∏ᶜ family X Y n

/-- Postcomposition on graded internal Hom. -/
noncomputable def map (X : GradedObject I C) {Y Y' : GradedObject I C} (f : Y ⟶ Y') :
    obj X Y ⟶ obj X Y' :=
  fun n ↦ Pi.lift fun i ↦
    Pi.π (family X Y n) i ≫ (ihom (X i)).map (f (i + n))

/-- Graded internal Hom with fixed source, functorial in the target. -/
@[stacks 0FR6 "graded internal Hom functor"]
noncomputable def functor (X : GradedObject I C) :
    GradedObject I C ⥤ GradedObject I C where
  obj := obj X
  map := map X
  map_id Y := by
    funext n
    apply Pi.hom_ext
    intro i
    simp [map, Pi.lift_π]
  map_comp f g := by
    funext n
    apply Pi.hom_ext
    intro i
    simp [map, Category.assoc, Pi.lift_π, Pi.lift_π_assoc]

/-- Currying a graded map degreewise into the defining products. -/
noncomputable def curry {X Y Z : GradedObject I C} (f : X ⊗ Z ⟶ Y) :
    Z ⟶ obj X Y :=
  fun n ↦ Pi.lift fun i ↦
    CategoryTheory.MonoidalClosed.curry
      (GradedObject.Monoidal.ιTensorObj X Z i n (i + n) (curryDegree i n) ≫ f (i + n))

/-- Uncurrying a graded internal-Hom map on every homogeneous tensor summand. -/
noncomputable def uncurry {X Y Z : GradedObject I C} (f : Z ⟶ obj X Y) :
    X ⊗ Z ⟶ Y :=
  fun _ ↦ GradedObject.Monoidal.tensorObjDesc fun i j h ↦
    (X i ◁ f j) ≫
      (X i ◁ Pi.π (family X Y j) i) ≫
        (ihom.ev (X i)).app (Y (i + j)) ≫ eqToHom (congrArg Y h)

set_option backward.isDefEq.respectTransparency false in
/-- Uncurrying after currying fixes every homogeneous tensor summand. -/
@[simp] theorem uncurry_curry {X Y Z : GradedObject I C} (f : X ⊗ Z ⟶ Y) :
    uncurry (curry f) = f := by
  funext n
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j h
  subst n
  simp only [uncurry, GradedObject.Monoidal.ι_tensorObjDesc,
    eqToHom_refl, Category.comp_id, ← whiskerLeft_comp_assoc]
  simp only [curry, Pi.lift_π]
  exact MonoidalClosed.uncurry_curry
    (GradedObject.Monoidal.ιTensorObj X Z i j (i + j) rfl ≫ f (i + j))

set_option backward.isDefEq.respectTransparency false in
/-- Currying after uncurrying fixes every projection of the internal Hom. -/
@[simp] theorem curry_uncurry {X Y Z : GradedObject I C} (f : Z ⟶ obj X Y) :
    curry (uncurry f) = f := by
  funext n
  apply Pi.hom_ext
  intro i
  simp only [curry, Pi.lift_π]
  simp only [uncurry,
    GradedObject.Monoidal.ι_tensorObjDesc, eqToHom_refl, Category.comp_id,
    ← whiskerLeft_comp_assoc]
  exact MonoidalClosed.curry_uncurry (f n ≫ Pi.π (family X Y n) i)

set_option backward.isDefEq.respectTransparency false in
/-- Uncurrying is natural in the graded tensor factor. -/
theorem uncurry_naturality_left {X Y Z Z' : GradedObject I C}
    (f : Z ⟶ Z') (g : Z' ⟶ obj X Y) :
    uncurry (f ≫ g) = X ◁ f ≫ uncurry g := by
  funext n
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j h
  subst n
  change GradedObject.Monoidal.ιTensorObj X Z i j (i + j) rfl ≫
      uncurry (f ≫ g) (i + j) =
    GradedObject.Monoidal.ιTensorObj X Z i j (i + j) rfl ≫
      GradedObject.Monoidal.tensorHom (𝟙 X) f (i + j) ≫ uncurry g (i + j)
  simp only [uncurry, Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
    GradedObject.Monoidal.ι_tensorObjDesc, eqToHom_refl, Category.comp_id]
  change X i ◁ (f j ≫ g j) ≫ X i ◁ Pi.π (family X Y j) i ≫
      (ihom.ev (X i)).app (Y (i + j)) =
    (𝟙 (X i) ⊗ₘ f j) ≫ X i ◁ g j ≫ X i ◁ Pi.π (family X Y j) i ≫
      (ihom.ev (X i)).app (Y (i + j))
  simp only [MonoidalCategory.id_tensorHom, whiskerLeft_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Currying is natural in the graded target. -/
theorem curry_naturality_right {X Y Y' Z : GradedObject I C}
    (f : X ⊗ Z ⟶ Y) (g : Y ⟶ Y') :
    curry (f ≫ g) = curry f ≫ map X g := by
  funext n
  apply Pi.hom_ext
  intro i
  simp [curry, map, Category.assoc, Pi.lift_π, Pi.lift_π_assoc,
    MonoidalClosed.curry_natural_right]

/-- The degreewise tensor/internal-Hom equivalence for graded objects. -/
@[stacks 0FR6 "graded tensor-Hom equivalence"]
noncomputable def homEquiv (X Z Y : GradedObject I C) :
    (X ⊗ Z ⟶ Y) ≃ (Z ⟶ obj X Y) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry

/-- The graded tensor/internal-Hom equivalence is natural in source and target. -/
noncomputable def coreHomEquiv (X : GradedObject I C) :
    Adjunction.CoreHomEquiv (tensorLeft X) (functor X) where
  homEquiv Z Y := homEquiv X Z Y
  homEquiv_naturality_left_symm f g := uncurry_naturality_left f g
  homEquiv_naturality_right f g := curry_naturality_right f g

/-- Tensoring by a graded object is left adjoint to its explicitly constructed graded internal
Hom functor. -/
@[stacks 0FR6 "graded tensor-Hom adjunction"]
noncomputable def adjunction (X : GradedObject I C) : tensorLeft X ⊣ functor X :=
  Adjunction.mkOfHomEquiv (coreHomEquiv X)

/-- The closed structure on a graded object supplied by products of ambient internal Homs. -/
@[implicit_reducible]
noncomputable def closed (X : GradedObject I C) : Closed X where
  rightAdj := functor X
  adj := adjunction X

/-- The convolution category of group-graded objects is monoidal closed when the ambient
category is monoidal closed and has products indexed by the grading group. -/
@[stacks 0FR6 "closed category of graded objects", instance_reducible]
noncomputable def monoidalClosed : MonoidalClosed (GradedObject I C) where
  closed := closed



end CategoryTheory.GradedObject.InternalHom

end
