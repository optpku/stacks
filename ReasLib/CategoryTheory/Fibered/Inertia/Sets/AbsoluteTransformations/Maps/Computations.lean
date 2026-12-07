module
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsoluteTransformations.Maps.Construction
@[expose] public section
universe u v vS w
namespace CategoryTheory
open BasedCategory BasedFunctor
open scoped Bicategory
namespace FiberedCategoryOver.Sets.Inertia
variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}
namespace forget
/-- The underlying based functor of set-fibred inertia forgetting. -/
@[simp]
theorem toBasedFunctor
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    FiberedCategoryOver.Sets.toBasedFunctor (forget X) =
      BasedCategory.Inertia.forget X.toBasedCategory := rfl
/-- The total functor of set-fibred inertia forgetting. -/
@[simp]
theorem toFunctor
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    FiberedCategoryOver.Sets.toFunctor (forget X) =
      RelativeInertia.forget X.toBasedCategory.toBase.toFunctor := rfl
/-- Forgetting an object returns its underlying object. -/
@[simp]
theorem obj
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C)
    (A : (FiberedCategoryOver.Sets.inertia X).total) :
    (FiberedCategoryOver.Sets.toFunctor (forget X)).obj A = A.obj := rfl
/-- Forgetting a morphism returns its underlying arrow. -/
@[simp]
theorem map
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C)
    {A B : (FiberedCategoryOver.Sets.inertia X).total} (φ : A ⟶ B) :
    (FiberedCategoryOver.Sets.toFunctor (forget X)).map φ =
      RelativeInertia.hom φ := rfl
end forget
namespace identitySection
/-- The underlying based functor of the identity section. -/
@[simp]
theorem toBasedFunctor
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    FiberedCategoryOver.Sets.toBasedFunctor (identitySection X) =
      BasedCategory.Inertia.identitySection X.toBasedCategory := rfl
/-- The total functor of the identity section. -/
@[simp]
theorem toFunctor
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    FiberedCategoryOver.Sets.toFunctor (identitySection X) =
      RelativeInertia.identitySection X.toBasedCategory.toBase.toFunctor := rfl
/-- The identity section preserves underlying objects. -/
@[simp]
theorem obj
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) (x : X.total) :
    ((FiberedCategoryOver.Sets.toFunctor (identitySection X)).obj x).obj = x := rfl
/-- The identity section selects the identity automorphism. -/
@[simp]
theorem aut
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) (x : X.total) :
    ((FiberedCategoryOver.Sets.toFunctor (identitySection X)).obj x).aut = 1 := rfl
/-- The identity section retains arrows. -/
@[simp]
theorem hom
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C)
    {x y : X.total} (f : x ⟶ y) :
    RelativeInertia.hom ((FiberedCategoryOver.Sets.toFunctor (identitySection X)).map f) = f := rfl
/-- The identity section is a right inverse to forgetting. -/
@[simp]
theorem comp_forget
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    identitySection X ≫ forget X = 𝟙 X := rfl
end identitySection
/-- Strictly discrete fibres make forgetting also a left inverse. -/
@[simp]
theorem forget.comp_identitySection
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    forget X ≫ identitySection X = 𝟙 (FiberedCategoryOver.Sets.inertia X) := by
  have aut_eq_one (A : RelativeInertia X.p) : A.aut = 1 := by
    apply Aut.ext
    apply X.p.map_injective
    exact A.mapAut_hom.trans (X.p.map_id A.obj).symm
  have based_ext {F G : (BasedCategory.inertia X.toBasedCategory) ⥤ᵇ
      (BasedCategory.inertia X.toBasedCategory)}
      (h : F.toFunctor = G.toFunctor) : F = G := by
    cases F
    cases G
    cases h
    rfl
  apply Bicategory.InducedBicategory.hom_ext
  apply based_ext
  apply Functor.hext
  · intro A
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq (aut_eq_one A).symm)
  · intro A B f
    rcases A with ⟨⟨a, α⟩, ha⟩
    rcases B with ⟨⟨b, β⟩, hb⟩
    have hα := aut_eq_one ⟨⟨a, α⟩, ha⟩
    have hβ := aut_eq_one ⟨⟨b, β⟩, hb⟩
    change α = 1 at hα
    change β = 1 at hβ
    cases hα
    cases hβ
    rfl
/-- The forward equivalence morphism is forgetting. -/
@[simp]
theorem forget.equivalence.hom
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    (forget.equivalence X).hom = forget X := rfl
/-- The inverse equivalence morphism is the identity section. -/
@[simp]
theorem forget.equivalence.inv
    (X : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C) :
    (forget.equivalence X).inv = identitySection X := rfl
end FiberedCategoryOver.Sets.Inertia
end CategoryTheory
