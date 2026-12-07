module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Computations.TwoCell

/-!
# Hom-functor and isomorphism computations for typed groupoid-fibred inertia

This leaf records the local hom functor and its action on isomorphisms,
including component-level readouts.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Groupoids.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

namespace mapFunctor

/-- The object action of the typed local hom functor is `map`. -/
@[simp]
theorem obj (F : X ⟶ Y) :
    (mapFunctor X Y).obj F = map F := rfl

/-- The morphism action of the typed local hom functor is `map₂`. -/
@[simp]
theorem map {F G : X ⟶ Y} (τ : F ⟶ G) :
    (mapFunctor X Y).map τ = map₂ τ := rfl

/-- The typed local hom action has the neutral component readout. -/
@[simp]
theorem map.app {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Groupoids.toNatTrans
      ((mapFunctor X Y).map τ)).app A =
      BasedCategory.Inertia.map₂.component
        (FiberedCategoryOver.Groupoids.toBasedNatTrans τ) A := rfl

/-- Every typed local hom-action component is vertical over the identity on the base. -/
theorem map.app.isHomLift {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    Y.inertia.p.IsHomLift (𝟙 (X.inertia.p.obj A))
      ((FiberedCategoryOver.Groupoids.toNatTrans
        ((mapFunctor X Y).map τ)).app A) := map₂.app.isHomLift τ A

/-- The typed local hom-action component has the original underlying arrow. -/
@[simp]
theorem map.app.underlying {F G : X ⟶ Y} (τ : F ⟶ G) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Groupoids.toNatTrans
          ((mapFunctor X Y).map τ)).app A) =
      (FiberedCategoryOver.Groupoids.toNatTrans τ).app A.obj := rfl

end mapFunctor

namespace mapIso

/-- The forward action on an isomorphism is the forward typed inertia `2`-cell. -/
@[simp]
theorem hom {F G : X ⟶ Y} (e : F ≅ G) :
    (mapIso e).hom = map₂ e.hom := rfl

/-- The inverse action on an isomorphism is the inverse typed inertia `2`-cell. -/
@[simp]
theorem inv {F G : X ⟶ Y} (e : F ≅ G) :
    (mapIso e).inv = map₂ e.inv := rfl

/-- The forward component of a typed inertia isomorphism is the neutral component. -/
@[simp]
theorem hom.app {F G : X ⟶ Y} (e : F ≅ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Groupoids.toNatTrans (mapIso e).hom).app A =
      BasedCategory.Inertia.map₂.component
        (FiberedCategoryOver.Groupoids.toBasedNatTrans e.hom) A := rfl

/-- The inverse component of a typed inertia isomorphism is the neutral component. -/
@[simp]
theorem inv.app {F G : X ⟶ Y} (e : F ≅ G) (A : X.inertia.total) :
    (FiberedCategoryOver.Groupoids.toNatTrans (mapIso e).inv).app A =
      BasedCategory.Inertia.map₂.component
        (FiberedCategoryOver.Groupoids.toBasedNatTrans e.inv) A := rfl

/-- The underlying arrow of a forward typed inertia-isomorphism component is the
original 2-cell component. -/
@[simp]
theorem hom.app.underlying {F G : X ⟶ Y} (e : F ≅ G) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Groupoids.toNatTrans (mapIso e).hom).app A) =
      (FiberedCategoryOver.Groupoids.toNatTrans e.hom).app A.obj := rfl

/-- Every forward typed inertia-isomorphism component is vertical over the identity on the base. -/
theorem hom.app.isHomLift {F G : X ⟶ Y} (e : F ≅ G) (A : X.inertia.total) :
    Y.inertia.p.IsHomLift (𝟙 (X.inertia.p.obj A))
      ((FiberedCategoryOver.Groupoids.toNatTrans (mapIso e).hom).app A) := map₂.app.isHomLift e.hom A

/-- The underlying arrow of an inverse typed inertia-isomorphism component is the
original inverse 2-cell component. -/
@[simp]
theorem inv.app.underlying {F G : X ⟶ Y} (e : F ≅ G) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Groupoids.toNatTrans (mapIso e).inv).app A) =
      (FiberedCategoryOver.Groupoids.toNatTrans e.inv).app A.obj := rfl

/-- Every inverse typed inertia-isomorphism component is vertical over the identity on the base. -/
theorem inv.app.isHomLift {F G : X ⟶ Y} (e : F ≅ G) (A : X.inertia.total) :
    Y.inertia.p.IsHomLift (𝟙 (X.inertia.p.obj A))
      ((FiberedCategoryOver.Groupoids.toNatTrans (mapIso e).inv).app A) := map₂.app.isHomLift e.inv A

end mapIso

end FiberedCategoryOver.Groupoids.Inertia

end CategoryTheory
