module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsolutePseudofunctor.Computations.Action

/-!
# Local-hom computations for setoid-fibred inertia

This leaf exposes the strict and ordinary packaged local-hom actions at the
total-category level.  The direct typed `map₂` action remains the data owner.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Setoids.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Setoids.{u, v, w, vS} C}

namespace strictPseudofunctor

/-- The strict packaged local-hom action has the direct typed total transformation. -/
@[simp] theorem mapFunctor.map.toNatTrans {F G : X ⟶ Y} (τ : F ⟶ G) :
    FiberedCategoryOver.Setoids.toNatTrans
        ((strictPseudofunctor C).mapFunctor X Y |>.map τ) =
      FiberedCategoryOver.Setoids.toNatTrans
        (FiberedCategoryOver.Setoids.Inertia.map₂ τ) := by rfl

/-- A strict packaged local-hom action evaluates to the neutral inertia component. -/
@[simp] theorem mapFunctor.map.app {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Setoids.toNatTrans
      ((strictPseudofunctor C).mapFunctor X Y |>.map τ)).app A =
      BasedCategory.Inertia.map₂.component
        (FiberedCategoryOver.Setoids.toBasedNatTrans τ) A := by rfl

/-- The underlying arrow of a strict packaged local-hom component is the original component. -/
@[simp] theorem mapFunctor.map.app.underlying
    {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Setoids.toNatTrans
          ((strictPseudofunctor C).mapFunctor X Y |>.map τ)).app A) =
      (FiberedCategoryOver.Setoids.toNatTrans τ).app A.obj := by rfl

/-- Every strict packaged local-hom component is vertical over the identity on its base object. -/
theorem mapFunctor.map.app.isHomLift
    {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Setoids.inertia Y).p.IsHomLift
      (𝟙 ((FiberedCategoryOver.Setoids.inertia X).p.obj A))
      ((FiberedCategoryOver.Setoids.toNatTrans
        ((strictPseudofunctor C).mapFunctor X Y |>.map τ)).app A) := by
  haveI := (FiberedCategoryOver.Setoids.toBasedNatTrans τ).isHomLift' A.obj
  refine IsHomLift.of_fac Y.inertia.p _ _ ?_ ?_ ?_
  · exact (FiberedCategoryOver.Setoids.toBasedFunctor F).w_obj A.obj
  · exact (FiberedCategoryOver.Setoids.toBasedFunctor G).w_obj A.obj
  · exact IsHomLift.fac Y.p (𝟙 (X.p.obj A.obj))
      ((FiberedCategoryOver.Setoids.toNatTrans τ).app A.obj)

/-- Strict packaged local-hom components are natural in total-category arrows. -/
@[reassoc] theorem mapFunctor.map.naturality
    {F G : X ⟶ Y} (τ : F ⟶ G)
    {A B : X.inertia.total} (f : A ⟶ B) :
    (FiberedCategoryOver.Setoids.toFunctor
      ((strictPseudofunctor C).mapFunctor X Y |>.obj F)).map f ≫
        (FiberedCategoryOver.Setoids.toNatTrans
          ((strictPseudofunctor C).mapFunctor X Y |>.map τ)).app B =
      (FiberedCategoryOver.Setoids.toNatTrans
        ((strictPseudofunctor C).mapFunctor X Y |>.map τ)).app A ≫
        (FiberedCategoryOver.Setoids.toFunctor
          ((strictPseudofunctor C).mapFunctor X Y |>.obj G)).map f := by
  apply InducedCategory.hom_ext
  apply Subtype.ext
  exact (FiberedCategoryOver.Setoids.toNatTrans τ).naturality (RelativeInertia.hom f)

/-- Strict packaged local-hom `2`-cells agree when all total components agree. -/
theorem mapFunctor.map.ext
    {F G : X ⟶ Y} {τ σ : F ⟶ G}
    (h : ∀ A : X.inertia.total,
      (FiberedCategoryOver.Setoids.toNatTrans
        ((strictPseudofunctor C).mapFunctor X Y |>.map τ)).app A =
        (FiberedCategoryOver.Setoids.toNatTrans
          ((strictPseudofunctor C).mapFunctor X Y |>.map σ)).app A) :
    ((strictPseudofunctor C).mapFunctor X Y).map τ =
      ((strictPseudofunctor C).mapFunctor X Y).map σ := by
  apply Bicategory.InducedBicategory.hom₂_ext
  apply BasedNatTrans.ext
  exact NatTrans.ext (funext h)

end strictPseudofunctor

namespace pseudofunctor

/-- The ordinary packaged local-hom action has the direct typed total transformation. -/
@[simp] theorem mapFunctor.map.toNatTrans {F G : X ⟶ Y} (τ : F ⟶ G) :
    FiberedCategoryOver.Setoids.toNatTrans
        ((pseudofunctor C).mapFunctor X Y |>.map τ) =
      FiberedCategoryOver.Setoids.toNatTrans
        (FiberedCategoryOver.Setoids.Inertia.map₂ τ) := by rfl

/-- An ordinary packaged local-hom action evaluates to the neutral inertia component. -/
@[simp] theorem mapFunctor.map.app {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Setoids.toNatTrans
      ((pseudofunctor C).mapFunctor X Y |>.map τ)).app A =
      BasedCategory.Inertia.map₂.component
        (FiberedCategoryOver.Setoids.toBasedNatTrans τ) A := by rfl

/-- The underlying arrow of an ordinary packaged local-hom component is the original component. -/
@[simp] theorem mapFunctor.map.app.underlying
    {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Setoids.toNatTrans
          ((pseudofunctor C).mapFunctor X Y |>.map τ)).app A) =
      (FiberedCategoryOver.Setoids.toNatTrans τ).app A.obj := by rfl

/-- Every ordinary packaged local-hom component is vertical over the identity on its base object. -/
theorem mapFunctor.map.app.isHomLift
    {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Setoids.inertia Y).p.IsHomLift
      (𝟙 ((FiberedCategoryOver.Setoids.inertia X).p.obj A))
      ((FiberedCategoryOver.Setoids.toNatTrans
        ((pseudofunctor C).mapFunctor X Y |>.map τ)).app A) := by
  haveI := (FiberedCategoryOver.Setoids.toBasedNatTrans τ).isHomLift' A.obj
  refine IsHomLift.of_fac Y.inertia.p _ _ ?_ ?_ ?_
  · exact (FiberedCategoryOver.Setoids.toBasedFunctor F).w_obj A.obj
  · exact (FiberedCategoryOver.Setoids.toBasedFunctor G).w_obj A.obj
  · exact IsHomLift.fac Y.p (𝟙 (X.p.obj A.obj))
      ((FiberedCategoryOver.Setoids.toNatTrans τ).app A.obj)

/-- Ordinary packaged local-hom components are natural in total-category arrows. -/
@[reassoc] theorem mapFunctor.map.naturality
    {F G : X ⟶ Y} (τ : F ⟶ G)
    {A B : X.inertia.total} (f : A ⟶ B) :
    (FiberedCategoryOver.Setoids.toFunctor
      ((pseudofunctor C).mapFunctor X Y |>.obj F)).map f ≫
        (FiberedCategoryOver.Setoids.toNatTrans
          ((pseudofunctor C).mapFunctor X Y |>.map τ)).app B =
      (FiberedCategoryOver.Setoids.toNatTrans
        ((pseudofunctor C).mapFunctor X Y |>.map τ)).app A ≫
        (FiberedCategoryOver.Setoids.toFunctor
          ((pseudofunctor C).mapFunctor X Y |>.obj G)).map f := by
  apply InducedCategory.hom_ext
  apply Subtype.ext
  exact (FiberedCategoryOver.Setoids.toNatTrans τ).naturality (RelativeInertia.hom f)

/-- Ordinary packaged local-hom `2`-cells agree when all total components agree. -/
theorem mapFunctor.map.ext
    {F G : X ⟶ Y} {τ σ : F ⟶ G}
    (h : ∀ A : X.inertia.total,
      (FiberedCategoryOver.Setoids.toNatTrans
        ((pseudofunctor C).mapFunctor X Y |>.map τ)).app A =
        (FiberedCategoryOver.Setoids.toNatTrans
          ((pseudofunctor C).mapFunctor X Y |>.map σ)).app A) :
    ((pseudofunctor C).mapFunctor X Y).map τ =
      ((pseudofunctor C).mapFunctor X Y).map σ := by
  apply Bicategory.InducedBicategory.hom₂_ext
  apply BasedNatTrans.ext
  exact NatTrans.ext (funext h)

end pseudofunctor

end FiberedCategoryOver.Setoids.Inertia

end CategoryTheory
