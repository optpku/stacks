module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.Comparison.Construction

/-!
# Fixed groupoid-fibred relative-inertia comparison computations

Object, morphism, and automorphism projections of the fixed relative-inertia
comparison.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Groupoids.RelativeInertia

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

section FixedPseudoPullbackOwner

variable {X Y :
  FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C}

/-- The base projection of a groupoid-fibred relative-inertia comparison object is the base of
its underlying inertia object. -/
@[simp] theorem diagonalComparison.obj.base (F : X ⟶ Y) (A : (relativeInertia F).total) :
    BasedCategory.PseudoPullback.baseObj
        ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).obj A) =
      X.p.obj A.obj := by
  rfl

/-- The first projection of a groupoid-fibred relative-inertia comparison object is its
underlying total-category object. -/
@[simp] theorem diagonalComparison.obj.fst (F : X ⟶ Y) (A : (relativeInertia F).total) :
    BasedCategory.PseudoPullback.fstObj
        ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).obj A) =
      A.obj := by
  rfl

/-- The second projection of a groupoid-fibred relative-inertia comparison object is its
underlying total-category object. -/
@[simp] theorem diagonalComparison.obj.snd (F : X ⟶ Y) (A : (relativeInertia F).total) :
    BasedCategory.PseudoPullback.sndObj
        ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).obj A) =
      A.obj := by
  rfl

/-- The base projection of a groupoid-fibred relative-inertia comparison morphism is the
projection of its underlying inertia arrow. -/
@[simp] theorem diagonalComparison.map.base
    (F : X ⟶ Y) {A B : (relativeInertia F).total} (φ : A ⟶ B) :
    BasedCategory.PseudoPullback.baseMap
        ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).map φ) =
      X.p.map (CategoryTheory.RelativeInertia.hom φ) := by
  rfl

/-- The first projection of a groupoid-fibred relative-inertia comparison morphism is its
underlying inertia arrow. -/
@[simp] theorem diagonalComparison.map.fst
    (F : X ⟶ Y) {A B : (relativeInertia F).total} (φ : A ⟶ B) :
    BasedCategory.PseudoPullback.fstMap
        ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).map φ) =
      CategoryTheory.RelativeInertia.hom φ := by
  rfl

/-- The second projection of a groupoid-fibred relative-inertia comparison morphism is its
underlying inertia arrow. -/
@[simp] theorem diagonalComparison.map.snd
    (F : X ⟶ Y) {A B : (relativeInertia F).total} (φ : A ⟶ B) :
    BasedCategory.PseudoPullback.sndMap
        ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).map φ) =
      CategoryTheory.RelativeInertia.hom φ := by
  rfl

/-- A groupoid-fibred relative-inertia comparison morphism forms the expected square between
the comparison automorphisms of its endpoints. -/
theorem diagonalComparison.map.comm
    (F : X ⟶ Y) {A B : (relativeInertia F).total} (φ : A ⟶ B) :
    CommSq
      ((FiberedCategoryOver.Groupoids.toFunctor (relativeDiagonal F)).map
        (CategoryTheory.RelativeInertia.hom φ))
      (BasedCategory.PseudoPullback.comparison
        ((FiberedCategoryOver.Groupoids.toFunctor
          (diagonalComparison F)).obj A))
      (BasedCategory.PseudoPullback.comparison
        ((FiberedCategoryOver.Groupoids.toFunctor
          (diagonalComparison F)).obj B))
      ((FiberedCategoryOver.Groupoids.toFunctor (relativeDiagonal F)).map
        (CategoryTheory.RelativeInertia.hom φ)) := by
  constructor
  apply BasedCategory.PseudoPullback.hom_ext
  · change CategoryTheory.RelativeInertia.hom φ ≫ B.aut.hom =
      A.aut.hom ≫ CategoryTheory.RelativeInertia.hom φ
    exact (CategoryTheory.RelativeInertia.hom.naturality
      (FiberedCategoryOver.Groupoids.toFunctor F) φ).symm
  · change CategoryTheory.RelativeInertia.hom φ ≫ 𝟙 B.obj =
      𝟙 A.obj ≫ CategoryTheory.RelativeInertia.hom φ
    simp

/-- The comparison automorphisms commute with the typed relative-diagonal image of every
groupoid-fibred relative-inertia morphism. -/
@[reassoc]
theorem diagonalComparison.map.naturality
    (F : X ⟶ Y) {A B : (relativeInertia F).total} (φ : A ⟶ B) :
    (FiberedCategoryOver.Groupoids.toFunctor (relativeDiagonal F)).map
        (CategoryTheory.RelativeInertia.hom φ) ≫
      BasedCategory.PseudoPullback.comparison
        ((FiberedCategoryOver.Groupoids.toFunctor
          (diagonalComparison F)).obj B) =
    BasedCategory.PseudoPullback.comparison
        ((FiberedCategoryOver.Groupoids.toFunctor
          (diagonalComparison F)).obj A) ≫
      (FiberedCategoryOver.Groupoids.toFunctor (relativeDiagonal F)).map
        (CategoryTheory.RelativeInertia.hom φ) := by
  exact (diagonalComparison.map.comm F φ).w

/-- The base component of the comparison stored by a groupoid-fibred relative-inertia
comparison object is an identity. -/
@[simp] theorem diagonalComparison.obj.aut.base (F : X ⟶ Y) (A : (relativeInertia F).total) :
    BasedCategory.PseudoPullback.baseMap
        (BasedCategory.PseudoPullback.comparison
          ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).obj A)) =
      𝟙 (X.p.obj A.obj) := by
  rfl

/-- The first component of the comparison stored by a groupoid-fibred relative-inertia
comparison object is its selected automorphism. -/
@[simp] theorem diagonalComparison.obj.aut.fst (F : X ⟶ Y) (A : (relativeInertia F).total) :
    BasedCategory.PseudoPullback.fstMap
        (BasedCategory.PseudoPullback.comparison
          ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).obj A)) =
      A.aut.hom := by
  rfl

/-- The second component of the comparison stored by a groupoid-fibred relative-inertia
comparison object is an identity. -/
@[simp] theorem diagonalComparison.obj.aut.snd (F : X ⟶ Y) (A : (relativeInertia F).total) :
    BasedCategory.PseudoPullback.sndMap
        (BasedCategory.PseudoPullback.comparison
          ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).obj A)) =
      𝟙 A.obj := by
  rfl

/-- The inverse comparison stored by a groupoid-fibred relative-inertia object has identity base
component. -/
@[simp] theorem diagonalComparison.obj.aut.inv.base
    (F : X ⟶ Y) (A : (relativeInertia F).total) :
    BasedCategory.PseudoPullback.baseMap
        (BasedCategory.PseudoPullback.comparisonIsoApp
          ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).obj A)).inv =
      𝟙 (X.p.obj A.obj) := by
  rfl

/-- The first inverse comparison component of a groupoid-fibred relative-inertia object is its
inverse selected automorphism. -/
@[simp] theorem diagonalComparison.obj.aut.inv.fst
    (F : X ⟶ Y) (A : (relativeInertia F).total) :
    BasedCategory.PseudoPullback.fstMap
        (BasedCategory.PseudoPullback.comparisonIsoApp
          ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).obj A)).inv =
      A.aut.inv := by
  rfl

/-- The second inverse comparison component of a groupoid-fibred relative-inertia object is an
identity. -/
@[simp] theorem diagonalComparison.obj.aut.inv.snd
    (F : X ⟶ Y) (A : (relativeInertia F).total) :
    BasedCategory.PseudoPullback.sndMap
        (BasedCategory.PseudoPullback.comparisonIsoApp
          ((FiberedCategoryOver.Groupoids.toFunctor (diagonalComparison F)).obj A)).inv =
      𝟙 A.obj := by
  rfl

end FixedPseudoPullbackOwner

end FiberedCategoryOver.Groupoids.RelativeInertia

end CategoryTheory
