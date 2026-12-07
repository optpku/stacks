module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsolutePseudofunctor.Computations.Action
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Functoriality.Computations.TwoCell

/-!
# Packaged two-cell computations for set-fibred inertia

This leaf exposes total-category components and naturality for the strict and ordinary packaged
pseudofunctors, while retaining the direct typed action as the data owner.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Sets.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Sets.{u, v, w, vS} C}

namespace strictPseudofunctor

/-- The total natural transformation underlying a strict packaged `2`-cell is the direct typed
inertia transformation. -/
@[simp] theorem map₂.toNatTrans {F G : X ⟶ Y} (τ : F ⟶ G) :
    FiberedCategoryOver.Sets.toNatTrans ((strictPseudofunctor C).map₂ τ) =
      FiberedCategoryOver.Sets.toNatTrans
        (FiberedCategoryOver.Sets.Inertia.map₂ τ) := by rfl

/-- A strict packaged `2`-cell evaluates to the neutral inertia component. -/
@[simp] theorem map₂.app {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Sets.toNatTrans
      ((strictPseudofunctor C).map₂ τ)).app A =
      BasedCategory.Inertia.map₂.component
        (FiberedCategoryOver.Sets.toBasedNatTrans τ) A := by rfl

/-- The underlying arrow of a strict packaged component is the original total component. -/
@[simp] theorem map₂.app.underlying {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Sets.toNatTrans
          ((strictPseudofunctor C).map₂ τ)).app A) =
      (FiberedCategoryOver.Sets.toNatTrans τ).app A.obj := by rfl

/-- Every strict packaged component is vertical over the identity on its base object. -/
theorem map₂.app.isHomLift {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Sets.inertia Y).p.IsHomLift
      (𝟙 ((FiberedCategoryOver.Sets.inertia X).p.obj A))
      ((FiberedCategoryOver.Sets.toNatTrans
        ((strictPseudofunctor C).map₂ τ)).app A) := by
  exact (FiberedCategoryOver.Sets.toBasedNatTrans
    ((strictPseudofunctor C).map₂ τ)).isHomLift' A

/-- Strict packaged components are natural in total-category arrows. -/
@[reassoc] theorem map₂.naturality {F G : X ⟶ Y} (τ : F ⟶ G)
    {A B : X.inertia.total} (f : A ⟶ B) :
    (FiberedCategoryOver.Sets.toFunctor
      ((strictPseudofunctor C).map F)).map f ≫
        (FiberedCategoryOver.Sets.toNatTrans
          ((strictPseudofunctor C).map₂ τ)).app B =
      (FiberedCategoryOver.Sets.toNatTrans
        ((strictPseudofunctor C).map₂ τ)).app A ≫
        (FiberedCategoryOver.Sets.toFunctor
          ((strictPseudofunctor C).map G)).map f := by
  exact (FiberedCategoryOver.Sets.toNatTrans
    ((strictPseudofunctor C).map₂ τ)).naturality f

/-- Two strict packaged `2`-cells agree when all total-category components agree. -/
theorem map₂.ext {F G : X ⟶ Y} {τ σ : F ⟶ G}
    (h : ∀ A : X.inertia.total,
      (FiberedCategoryOver.Sets.toNatTrans
        ((strictPseudofunctor C).map₂ τ)).app A =
        (FiberedCategoryOver.Sets.toNatTrans
          ((strictPseudofunctor C).map₂ σ)).app A) :
    (strictPseudofunctor C).map₂ τ = (strictPseudofunctor C).map₂ σ := by
  apply Bicategory.InducedBicategory.hom₂_ext
  apply BasedNatTrans.ext
  exact NatTrans.ext (funext h)

end strictPseudofunctor

namespace pseudofunctor

/-- The total natural transformation underlying an ordinary packaged `2`-cell is the direct
typed inertia transformation. -/
@[simp] theorem map₂.toNatTrans {F G : X ⟶ Y} (τ : F ⟶ G) :
    FiberedCategoryOver.Sets.toNatTrans ((pseudofunctor C).map₂ τ) =
      FiberedCategoryOver.Sets.toNatTrans
        (FiberedCategoryOver.Sets.Inertia.map₂ τ) := by rfl

/-- An ordinary packaged `2`-cell evaluates to the neutral inertia component. -/
@[simp] theorem map₂.app {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Sets.toNatTrans
      ((pseudofunctor C).map₂ τ)).app A =
      BasedCategory.Inertia.map₂.component
        (FiberedCategoryOver.Sets.toBasedNatTrans τ) A := by rfl

/-- The underlying arrow of an ordinary packaged component is the original total component. -/
@[simp] theorem map₂.app.underlying {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Sets.toNatTrans
          ((pseudofunctor C).map₂ τ)).app A) =
      (FiberedCategoryOver.Sets.toNatTrans τ).app A.obj := by rfl

/-- Every ordinary packaged component is vertical over the identity on its base object. -/
theorem map₂.app.isHomLift {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Sets.inertia Y).p.IsHomLift
      (𝟙 ((FiberedCategoryOver.Sets.inertia X).p.obj A))
      ((FiberedCategoryOver.Sets.toNatTrans
        ((pseudofunctor C).map₂ τ)).app A) := by
  exact (FiberedCategoryOver.Sets.toBasedNatTrans
    ((pseudofunctor C).map₂ τ)).isHomLift' A

/-- Ordinary packaged components are natural in total-category arrows. -/
@[reassoc] theorem map₂.naturality {F G : X ⟶ Y} (τ : F ⟶ G)
    {A B : X.inertia.total} (f : A ⟶ B) :
    (FiberedCategoryOver.Sets.toFunctor ((pseudofunctor C).map F)).map f ≫
        (FiberedCategoryOver.Sets.toNatTrans
          ((pseudofunctor C).map₂ τ)).app B =
      (FiberedCategoryOver.Sets.toNatTrans
        ((pseudofunctor C).map₂ τ)).app A ≫
        (FiberedCategoryOver.Sets.toFunctor ((pseudofunctor C).map G)).map f := by
  exact (FiberedCategoryOver.Sets.toNatTrans
    ((pseudofunctor C).map₂ τ)).naturality f

/-- Two ordinary packaged `2`-cells agree when all total-category components agree. -/
theorem map₂.ext {F G : X ⟶ Y} {τ σ : F ⟶ G}
    (h : ∀ A : X.inertia.total,
      (FiberedCategoryOver.Sets.toNatTrans
        ((pseudofunctor C).map₂ τ)).app A =
        (FiberedCategoryOver.Sets.toNatTrans
          ((pseudofunctor C).map₂ σ)).app A) :
    (pseudofunctor C).map₂ τ = (pseudofunctor C).map₂ σ := by
  apply Bicategory.InducedBicategory.hom₂_ext
  apply BasedNatTrans.ext
  exact NatTrans.ext (funext h)

end pseudofunctor

end FiberedCategoryOver.Sets.Inertia

end CategoryTheory
