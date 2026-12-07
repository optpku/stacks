module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsoluteTransformations.StrongTrans.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.StrongTrans.Forget.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.StrongTrans.IdentitySection.Computations

/-!
# Strong transformation computations for set-fibred inertia

Component, naturality, equivalence, and inverse-transformation readouts.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace FiberedCategoryOver.Sets.Inertia

variable {C : Type u} [Category.{v} C]

/-- Vertical two-cells into a set-fibred category are determined by their base maps. -/
private theorem twoCell_eq
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    {F G : X ⟶ Y} (α β : F ⟶ G) : α = β := by
  letI : Functor.IsFibered.InSetoids Y.p :=
    BasedCategory.isFiberedInSets.le_isFiberedInSetoids Y.toBasedCategory Y.property
  letI : Y.p.Faithful :=
    (inferInstance : Functor.IsFibered.InSetoids Y.p).toFaithful
  apply Bicategory.InducedBicategory.hom₂_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext x
  apply Y.p.map_injective
  letI := α.hom.isHomLift' x
  letI := β.hom.isHomLift' x
  rw [IsHomLift.fac' Y.p (𝟙 (X.p.obj x)) (α.hom.toNatTrans.app x),
    IsHomLift.fac' Y.p (𝟙 (X.p.obj x)) (β.hom.toNatTrans.app x)]

/-- In the locally thin bicategory of set-fibred categories, the two functors determine an
adjoint equivalence. -/
private theorem equivalence_eq_of_hom_inv
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (e₁ e₂ : X ≌ Y) (hhom : e₁.hom = e₂.hom) (hinv : e₁.inv = e₂.inv) : e₁ = e₂ := by
  cases e₁ with
  | mk hom₁ inv₁ unit₁ counit₁ triangle₁ =>
    cases e₂ with
    | mk hom₂ inv₂ unit₂ counit₂ triangle₂ =>
      dsimp only at hhom hinv
      cases hhom
      cases hinv
      have hu : unit₁ = unit₂ := Iso.ext (twoCell_eq _ _)
      have hc : counit₁ = counit₂ := Iso.ext (twoCell_eq _ _)
      cases hu
      cases hc
      rfl

namespace forget.strongTrans

/-- The component of set-fibred inertia forgetting is the concrete forgetful morphism. -/
@[simp] theorem app (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    (forget.strongTrans C).app X = forget X := by rfl

/-- The naturality isomorphism of set-fibred inertia forgetting is the full-subbicategory lift
of the explicit based naturality isomorphism. -/
@[simp] theorem naturality {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C} (F : X ⟶ Y) :
    (forget.strongTrans C).naturality F =
      Bicategory.InducedBicategory.isoMk
        (BasedCategory.Inertia.forget.naturalityIso
          (FiberedCategoryOver.Sets.toBasedFunctor F)) := by rfl

/-- The forward objectwise naturality component is the neutral based-inertia forgetful
comparison. -/
@[simp]
theorem naturality.hom.app
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (A : (FiberedCategoryOver.Sets.inertia X).total) :
    ((forget.strongTrans C).naturality F).hom.hom.toNatTrans.app A =
      (BasedCategory.Inertia.forget.naturalityIso.component
        (FiberedCategoryOver.Sets.toBasedFunctor F) A).hom := by rfl

/-- The inverse objectwise naturality component is the inverse neutral based-inertia
forgetful comparison. -/
@[simp]
theorem naturality.inv.app
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (A : (FiberedCategoryOver.Sets.inertia X).total) :
    ((forget.strongTrans C).naturality F).inv.hom.toNatTrans.app A =
      (BasedCategory.Inertia.forget.naturalityIso.component
        (FiberedCategoryOver.Sets.toBasedFunctor F) A).inv := by rfl

/-- The forward objectwise naturality component has identity underlying arrow. -/
@[simp]
theorem naturality.hom.app.underlying
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (A : (FiberedCategoryOver.Sets.inertia X).total) :
    ((forget.strongTrans C).naturality F).hom.hom.toNatTrans.app A =
      𝟙 ((FiberedCategoryOver.Sets.toBasedFunctor F).toFunctor.obj A.obj) := by rfl

/-- The inverse objectwise naturality component has identity underlying arrow. -/
@[simp]
theorem naturality.inv.app.underlying
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (A : (FiberedCategoryOver.Sets.inertia X).total) :
    ((forget.strongTrans C).naturality F).inv.hom.toNatTrans.app A =
      𝟙 ((FiberedCategoryOver.Sets.toBasedFunctor F).toFunctor.obj A.obj) := by rfl

/-- The forward objectwise naturality component lies over the identity of the base. -/
theorem naturality.hom.app.isHomLift
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (A : (FiberedCategoryOver.Sets.inertia X).total) :
    Y.p.IsHomLift (𝟙 ((FiberedCategoryOver.Sets.inertia X).p.obj A))
      (((forget.strongTrans C).naturality F).hom.hom.toNatTrans.app A) := by
  rw [naturality.hom.app F A]
  exact BasedCategory.Inertia.forget.naturalityIso.component.isHomLift _ _

/-- The inverse objectwise naturality component lies over the identity of the base. -/
theorem naturality.inv.app.isHomLift
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (A : (FiberedCategoryOver.Sets.inertia X).total) :
    Y.p.IsHomLift (𝟙 ((FiberedCategoryOver.Sets.inertia X).p.obj A))
      (((forget.strongTrans C).naturality F).inv.hom.toNatTrans.app A) := by
  rw [naturality.inv.app F A]
  exact BasedCategory.Inertia.forget.naturalityIso.component.inv.isHomLift _ _

end forget.strongTrans

/-- Evaluating the pointwise-equivalence data gives the canonical inertia equivalence. -/
@[simp]
theorem forget.pointwiseEquivalence.app
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    (forget.pointwiseEquivalence C).app X = forget.equivalence X := by
  apply equivalence_eq_of_hom_inv
  · rfl
  · rfl

/-- The forward strong transformation of the pseudofunctor equivalence is inertia forgetting. -/
@[simp]
theorem forget.pseudofunctorEquivalence.hom :
    (forget.pseudofunctorEquivalence.{u, v, vS, w} C).hom =
      forget.strongTrans.{u, v, vS, w} C := by rfl

/-- The forward component of the pseudofunctor equivalence is inertia forgetting. -/
@[simp]
theorem forget.pseudofunctorEquivalence.hom.app
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    (forget.pseudofunctorEquivalence C).hom.app X = forget X := by rfl

/-- The inverse component of the pseudofunctor equivalence is the identity section. -/
@[simp]
theorem forget.pseudofunctorEquivalence.inv.app
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    (forget.pseudofunctorEquivalence C).inv.app X = identitySection X := by rfl

/-- Evaluating the pseudofunctor equivalence gives the canonical objectwise inertia
equivalence. -/
@[simp]
theorem forget.pseudofunctorEquivalence.app
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    (forget.pseudofunctorEquivalence C).app X = forget.equivalence X := by
  apply equivalence_eq_of_hom_inv
  · rfl
  · rfl

namespace identitySection.strongTrans

/-- The component of the identity-section strong transformation is the concrete identity
section. -/
@[simp] theorem app (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    (identitySection.strongTrans C).app X = identitySection X := by rfl

/-- The identity-section naturality isomorphism is the full-subbicategory lift of the explicit
based naturality isomorphism. -/
@[simp] theorem naturality {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C} (F : X ⟶ Y) :
    (identitySection.strongTrans C).naturality F =
      Bicategory.InducedBicategory.isoMk
        (BasedCategory.Inertia.identitySection.naturalityIso
          (FiberedCategoryOver.Sets.toBasedFunctor F)) := by rfl

/-- The forward objectwise naturality component is the neutral based-inertia
identity-section comparison. -/
@[simp]
theorem naturality.hom.app
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (x : X.total) :
    ((identitySection.strongTrans C).naturality F).hom.hom.toNatTrans.app x =
      (BasedCategory.Inertia.identitySection.naturalityIso.component
        (FiberedCategoryOver.Sets.toBasedFunctor F) x).hom := by rfl

/-- The inverse objectwise naturality component is the inverse neutral based-inertia
identity-section comparison. -/
@[simp]
theorem naturality.inv.app
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (x : X.total) :
    ((identitySection.strongTrans C).naturality F).inv.hom.toNatTrans.app x =
      (BasedCategory.Inertia.identitySection.naturalityIso.component
        (FiberedCategoryOver.Sets.toBasedFunctor F) x).inv := by rfl

/-- The forward objectwise identity-section naturality component has identity underlying
arrow. -/
@[simp]
theorem naturality.hom.app.underlying
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (x : X.total) :
    CategoryTheory.RelativeInertia.hom
        (((identitySection.strongTrans C).naturality F).hom.hom.toNatTrans.app x) =
      𝟙 ((FiberedCategoryOver.Sets.toBasedFunctor F).toFunctor.obj x) := by rfl

/-- The inverse objectwise identity-section naturality component has identity underlying
arrow. -/
@[simp]
theorem naturality.inv.app.underlying
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (x : X.total) :
    CategoryTheory.RelativeInertia.hom
        (((identitySection.strongTrans C).naturality F).inv.hom.toNatTrans.app x) =
      𝟙 ((FiberedCategoryOver.Sets.toBasedFunctor F).toFunctor.obj x) := by rfl

/-- The forward objectwise identity-section naturality component lies over the identity of
the base. -/
theorem naturality.hom.app.isHomLift
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (x : X.total) :
    (FiberedCategoryOver.Sets.inertia Y).p.IsHomLift (𝟙 (X.p.obj x))
      (((identitySection.strongTrans C).naturality F).hom.hom.toNatTrans.app x) := by
  rw [naturality.hom.app F x]
  exact BasedCategory.Inertia.identitySection.naturalityIso.component.isHomLift _ _

/-- The inverse objectwise identity-section naturality component lies over the identity of
the base. -/
theorem naturality.inv.app.isHomLift
    {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
    (F : X ⟶ Y) (x : X.total) :
    (FiberedCategoryOver.Sets.inertia Y).p.IsHomLift (𝟙 (X.p.obj x))
      (((identitySection.strongTrans C).naturality F).inv.hom.toNatTrans.app x) := by
  rw [naturality.inv.app F x]
  exact BasedCategory.Inertia.identitySection.naturalityIso.component.inv.isHomLift _ _

/-- The identity section is the inverse transformation in the canonical set-fibred inertia
pseudofunctor equivalence. -/
theorem eq_inv :
    identitySection.strongTrans.{u, v, vS, w} C =
      (forget.pseudofunctorEquivalence.{u, v, vS, w} C).inv := by
  have hext : ∀ (θ₁ θ₂ :
      Pseudofunctor.StrongTrans
        (Pseudofunctor.id (FiberedCategoryOver.Sets.{u, v, max w vS, vS} C))
        (pseudofunctor C)),
      θ₁.app = θ₂.app →
      HEq (@Pseudofunctor.StrongTrans.naturality _ _ _ _ _ _ θ₁)
        (@Pseudofunctor.StrongTrans.naturality _ _ _ _ _ _ θ₂) → θ₁ = θ₂ := by
    intro θ₁ θ₂ happ hnat
    cases θ₁
    cases θ₂
    dsimp only at happ hnat
    cases happ
    cases hnat
    rfl
  refine hext (identitySection.strongTrans C)
    (forget.pseudofunctorEquivalence C).inv rfl ?_
  apply heq_of_eq
  funext X Y F
  exact Iso.ext (twoCell_eq _ _)

end identitySection.strongTrans

end FiberedCategoryOver.Sets.Inertia

end CategoryTheory
