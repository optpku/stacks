module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsolutePseudofunctor.Computations.Action
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Functoriality.Comparison.Composition

/-! # Composition comparison computations for setoid-fibred inertia -/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Setoids.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Setoids.{u, v, w, vS} C}

namespace strictPseudofunctor

/-- The strict composition comparison is the direct typed inertia comparison. -/
@[simp] theorem mapComp {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    (strictPseudofunctor C).mapComp F G = Inertia.mapCompIso F G := by
  rfl

/-- The forward strict composition-comparison cell forgets to the neutral based comparison. -/
@[simp] theorem mapComp.hom.toBasedNatTrans
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    FiberedCategoryOver.Setoids.toBasedNatTrans
        ((strictPseudofunctor C).mapComp F G).hom =
      (BasedCategory.Inertia.mapCompIso
        (FiberedCategoryOver.Setoids.toBasedFunctor F)
        (FiberedCategoryOver.Setoids.toBasedFunctor G)).hom := by
  rw [mapComp]
  exact Inertia.mapCompIso.hom.toBasedNatTrans F G

/-- The inverse strict composition-comparison cell forgets to the neutral based comparison. -/
@[simp] theorem mapComp.inv.toBasedNatTrans
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    FiberedCategoryOver.Setoids.toBasedNatTrans
        ((strictPseudofunctor C).mapComp F G).inv =
      (BasedCategory.Inertia.mapCompIso
        (FiberedCategoryOver.Setoids.toBasedFunctor F)
        (FiberedCategoryOver.Setoids.toBasedFunctor G)).inv := by
  rw [mapComp]
  exact Inertia.mapCompIso.inv.toBasedNatTrans F G

/-- The forward strict composition-comparison component is the neutral component. -/
@[simp] theorem mapComp.hom.app
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : X.inertia.total) :
    (FiberedCategoryOver.Setoids.toNatTrans
        ((strictPseudofunctor C).mapComp F G).hom).app A =
      (BasedCategory.Inertia.mapCompIso.app
        (FiberedCategoryOver.Setoids.toBasedFunctor F)
        (FiberedCategoryOver.Setoids.toBasedFunctor G) A).hom := by
  rw [mapComp]
  exact Inertia.mapCompIso.hom.app F G A

/-- The inverse strict composition-comparison component is the neutral component. -/
@[simp] theorem mapComp.inv.app
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : X.inertia.total) :
    (FiberedCategoryOver.Setoids.toNatTrans
        ((strictPseudofunctor C).mapComp F G).inv).app A =
      (BasedCategory.Inertia.mapCompIso.app
        (FiberedCategoryOver.Setoids.toBasedFunctor F)
        (FiberedCategoryOver.Setoids.toBasedFunctor G) A).inv := by
  rw [mapComp]
  exact Inertia.mapCompIso.inv.app F G A

/-- The underlying arrow of a forward strict composition component is an identity. -/
@[simp] theorem mapComp.hom.app.underlying
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Setoids.toNatTrans
          ((strictPseudofunctor C).mapComp F G).hom).app A) =
      𝟙 (((BasedCategory.Inertia.map
        (FiberedCategoryOver.Setoids.toBasedFunctor F)).comp
          (BasedCategory.Inertia.map
            (FiberedCategoryOver.Setoids.toBasedFunctor G))).obj A).obj := by
  rw [mapComp]
  exact Inertia.mapCompIso.hom.app.underlying F G A

/-- The underlying arrow of an inverse strict composition component is an identity. -/
@[simp] theorem mapComp.inv.app.underlying
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Setoids.toNatTrans
          ((strictPseudofunctor C).mapComp F G).inv).app A) =
      𝟙 (((BasedCategory.Inertia.map
        (FiberedCategoryOver.Setoids.toBasedFunctor F)).comp
          (BasedCategory.Inertia.map
            (FiberedCategoryOver.Setoids.toBasedFunctor G))).obj A).obj := by
  rw [mapComp]
  exact Inertia.mapCompIso.inv.app.underlying F G A

end strictPseudofunctor

namespace pseudofunctor

/-- The ordinary composition comparison is the direct typed inertia comparison. -/
@[simp] theorem mapComp {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    (pseudofunctor C).mapComp F G = Inertia.mapCompIso F G := by
  simpa [pseudofunctor] using strictPseudofunctor.mapComp (C := C) F G

/-- The forward ordinary composition-comparison cell forgets to the neutral based comparison. -/
@[simp] theorem mapComp.hom.toBasedNatTrans
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    FiberedCategoryOver.Setoids.toBasedNatTrans ((pseudofunctor C).mapComp F G).hom =
      (BasedCategory.Inertia.mapCompIso
        (FiberedCategoryOver.Setoids.toBasedFunctor F)
        (FiberedCategoryOver.Setoids.toBasedFunctor G)).hom := by
  rw [mapComp]
  exact Inertia.mapCompIso.hom.toBasedNatTrans F G

/-- The inverse ordinary composition-comparison cell forgets to the neutral based comparison. -/
@[simp] theorem mapComp.inv.toBasedNatTrans
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    FiberedCategoryOver.Setoids.toBasedNatTrans ((pseudofunctor C).mapComp F G).inv =
      (BasedCategory.Inertia.mapCompIso
        (FiberedCategoryOver.Setoids.toBasedFunctor F)
        (FiberedCategoryOver.Setoids.toBasedFunctor G)).inv := by
  rw [mapComp]
  exact Inertia.mapCompIso.inv.toBasedNatTrans F G

/-- The forward ordinary composition-comparison component is the neutral component. -/
@[simp] theorem mapComp.hom.app
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : X.inertia.total) :
    (FiberedCategoryOver.Setoids.toNatTrans
        ((pseudofunctor C).mapComp F G).hom).app A =
      (BasedCategory.Inertia.mapCompIso.app
        (FiberedCategoryOver.Setoids.toBasedFunctor F)
        (FiberedCategoryOver.Setoids.toBasedFunctor G) A).hom := by
  rw [mapComp]
  exact Inertia.mapCompIso.hom.app F G A

/-- The inverse ordinary composition-comparison component is the neutral component. -/
@[simp] theorem mapComp.inv.app
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : X.inertia.total) :
    (FiberedCategoryOver.Setoids.toNatTrans
        ((pseudofunctor C).mapComp F G).inv).app A =
      (BasedCategory.Inertia.mapCompIso.app
        (FiberedCategoryOver.Setoids.toBasedFunctor F)
        (FiberedCategoryOver.Setoids.toBasedFunctor G) A).inv := by
  rw [mapComp]
  exact Inertia.mapCompIso.inv.app F G A

/-- The underlying arrow of a forward ordinary composition component is an identity. -/
@[simp] theorem mapComp.hom.app.underlying
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Setoids.toNatTrans
          ((pseudofunctor C).mapComp F G).hom).app A) =
      𝟙 (((BasedCategory.Inertia.map
        (FiberedCategoryOver.Setoids.toBasedFunctor F)).comp
          (BasedCategory.Inertia.map
            (FiberedCategoryOver.Setoids.toBasedFunctor G))).obj A).obj := by
  rw [mapComp]
  exact Inertia.mapCompIso.hom.app.underlying F G A

/-- The underlying arrow of an inverse ordinary composition component is an identity. -/
@[simp] theorem mapComp.inv.app.underlying
    {Z : FiberedCategoryOver.Setoids.{u, v, w, vS} C}
    (F : X ⟶ Y) (G : Y ⟶ Z) (A : X.inertia.total) :
    RelativeInertia.hom
        ((FiberedCategoryOver.Setoids.toNatTrans
          ((pseudofunctor C).mapComp F G).inv).app A) =
      𝟙 (((BasedCategory.Inertia.map
        (FiberedCategoryOver.Setoids.toBasedFunctor F)).comp
          (BasedCategory.Inertia.map
            (FiberedCategoryOver.Setoids.toBasedFunctor G))).obj A).obj := by
  rw [mapComp]
  exact Inertia.mapCompIso.inv.app.underlying F G A

end pseudofunctor

end FiberedCategoryOver.Setoids.Inertia

end CategoryTheory
