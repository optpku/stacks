module
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsoluteTransformations.Maps.Construction
@[expose] public section
universe u v vS w
namespace CategoryTheory
open BasedCategory BasedFunctor
namespace FiberedCategoryOver.Setoids
open scoped Bicategory
variable {C : Type u} [Category.{v} C]
namespace Inertia
variable {X Y : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C}
/-- The underlying based functor of setoid-fibred inertia forgetting. -/
@[simp]
theorem forget.toBasedFunctor
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) :
    FiberedCategoryOver.Setoids.toBasedFunctor (forget X) =
      BasedCategory.Inertia.forget X.toBasedCategory := rfl

/-- The total functor of setoid-fibred inertia forgetting. -/
@[simp]
theorem forget.toFunctor
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) :
    FiberedCategoryOver.Setoids.toFunctor (forget X) =
      CategoryTheory.RelativeInertia.forget X.toBasedCategory.toBase.toFunctor := rfl

/-- Forgetting an object returns its underlying object. -/
@[simp]
theorem forget.obj
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C)
    (A : (FiberedCategoryOver.Setoids.inertia X).total) :
    (FiberedCategoryOver.Setoids.toFunctor (forget X)).obj A = A.obj := rfl

/-- Forgetting a morphism returns its underlying arrow. -/
@[simp]
theorem forget.map
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C)
    {A B : (FiberedCategoryOver.Setoids.inertia X).total} (φ : A ⟶ B) :
    (FiberedCategoryOver.Setoids.toFunctor (forget X)).map φ =
      CategoryTheory.RelativeInertia.hom φ := rfl

/-- The underlying based functor of the identity section. -/
@[simp]
theorem identitySection.toBasedFunctor
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) :
    FiberedCategoryOver.Setoids.toBasedFunctor (identitySection X) =
      BasedCategory.Inertia.identitySection X.toBasedCategory := rfl

/-- The total functor of the identity section. -/
@[simp]
theorem identitySection.toFunctor
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) :
    FiberedCategoryOver.Setoids.toFunctor (identitySection X) =
      CategoryTheory.RelativeInertia.identitySection X.toBasedCategory.toBase.toFunctor := rfl

/-- The identity section preserves underlying objects. -/
@[simp]
theorem identitySection.obj
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) (x : X.total) :
    ((FiberedCategoryOver.Setoids.toFunctor (identitySection X)).obj x).obj = x := rfl

/-- The identity section selects the identity automorphism. -/
@[simp]
theorem identitySection.aut
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) (x : X.total) :
    ((FiberedCategoryOver.Setoids.toFunctor (identitySection X)).obj x).aut = 1 := rfl

/-- The identity section retains arrows. -/
@[simp]
theorem identitySection.hom
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C)
    {x y : X.total} (f : x ⟶ y) :
    CategoryTheory.RelativeInertia.hom
        ((FiberedCategoryOver.Setoids.toFunctor (identitySection X)).map f) = f := rfl

/-- The identity section is a right inverse to forgetting. -/
@[simp]
theorem identitySection.comp_forget
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) :
    identitySection X ≫ forget X = 𝟙 X := rfl

/-- Thin fibres make the identity section also a left inverse. -/
@[simp]
theorem forget.comp_identitySection
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) :
    forget X ≫ identitySection X = 𝟙 (FiberedCategoryOver.Setoids.inertia X) := by
  have hAut (A : CategoryTheory.RelativeInertia X.toBasedCategory.toBase.toFunctor) :
      A.aut = 1 := by
    apply Iso.ext
    apply X.2.toFaithful.map_injective
    exact (congrArg Iso.hom A.2).trans (X.toBasedCategory.toBase.toFunctor.map_id A.obj).symm
  have hobj (A : CategoryTheory.RelativeInertia X.toBasedCategory.toBase.toFunctor) :
      CategoryTheory.RelativeInertia.identitySection.obj X.toBasedCategory.toBase.toFunctor A.obj = A := by
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq (hAut A).symm)
  have hfun :
      CategoryTheory.RelativeInertia.forget X.toBasedCategory.toBase.toFunctor ⋙
          CategoryTheory.RelativeInertia.identitySection X.toBasedCategory.toBase.toFunctor =
        𝟭 (CategoryTheory.RelativeInertia X.toBasedCategory.toBase.toFunctor) := by
    refine Functor.hext hobj ?_
    intro A B f
    rcases A with ⟨⟨a, α⟩, ha⟩
    rcases B with ⟨⟨b, β⟩, hb⟩
    have hα := hAut ⟨⟨a, α⟩, ha⟩
    have hβ := hAut ⟨⟨b, β⟩, hb⟩
    change α = 1 at hα
    change β = 1 at hβ
    subst α
    subst β
    rfl
  apply Bicategory.InducedBicategory.hom_ext
  have hinj : Function.Injective
      (fun F : BasedFunctor (BasedCategory.inertia X.toBasedCategory)
        (BasedCategory.inertia X.toBasedCategory) ↦ F.toFunctor) := by
    intro F G h
    cases F
    cases G
    cases h
    rfl
  exact hinj hfun

/-- The forward equivalence morphism is forgetting. -/
@[simp]
theorem forget.equivalence.hom
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) :
    (forget.equivalence X).hom = forget X := rfl

/-- The inverse equivalence morphism is the identity section. -/
@[simp]
theorem forget.equivalence.inv
    (X : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C) :
    (forget.equivalence X).inv = identitySection X := rfl
end Inertia
end FiberedCategoryOver.Setoids
end CategoryTheory
