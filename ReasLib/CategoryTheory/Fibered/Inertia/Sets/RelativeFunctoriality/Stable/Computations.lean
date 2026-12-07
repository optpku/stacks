module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.RelativeFunctoriality.Stable.Construction
import Mathlib.Tactic.CrossRefAttribute

/-! Stable-universe set-fibred relative inertia computations. -/

@[expose] public section

universe u v vS w

namespace CategoryTheory
open BasedCategory BasedFunctor
namespace FiberedCategoryOver.Sets
open scoped Bicategory
variable {C : Type u} [Category.{v} C]
namespace RelativeInertia
variable {X Y : FiberedCategoryOver.Sets.{u, v, max w vS, vS} C}

/-- The based functor underlying relative-inertia forgetting is the neutral forgetful map. -/
@[simp]
theorem forget.toBasedFunctor (F : X ⟶ Y) :
    FiberedCategoryOver.Sets.toBasedFunctor (forget F) =
      BasedCategory.RelativeInertia.forget
        (FiberedCategoryOver.Sets.toBasedFunctor F) := rfl

/-- The total functor underlying relative-inertia forgetting is neutral. -/
@[simp]
theorem forget.toFunctor (F : X ⟶ Y) :
    FiberedCategoryOver.Sets.toFunctor (forget F) =
      CategoryTheory.RelativeInertia.forget
        (FiberedCategoryOver.Sets.toFunctor F) := rfl

/-- The based functor underlying the relative identity section is the neutral section. -/
@[simp]
theorem identitySection.toBasedFunctor (F : X ⟶ Y) :
    FiberedCategoryOver.Sets.toBasedFunctor (identitySection F) =
      BasedCategory.RelativeInertia.identitySection
        (FiberedCategoryOver.Sets.toBasedFunctor F) := rfl

/-- The total functor underlying the relative identity section is the neutral section. -/
@[simp]
theorem identitySection.toFunctor (F : X ⟶ Y) :
    FiberedCategoryOver.Sets.toFunctor (identitySection F) =
      CategoryTheory.RelativeInertia.identitySection
        (FiberedCategoryOver.Sets.toFunctor F) := rfl

/-- Forgetting a set-fibred relative-inertia object returns its underlying source object. -/
@[simp]
theorem forget.obj
    (F : X ⟶ Y)
    (A : (FiberedCategoryOver.Sets.relativeInertia F).total) :
    (FiberedCategoryOver.Sets.toFunctor (forget F)).obj A = A.obj := rfl

/-- Forgetting a set-fibred relative-inertia morphism returns its underlying source arrow. -/
@[simp]
theorem forget.map
    (F : X ⟶ Y)
    {A B : (FiberedCategoryOver.Sets.relativeInertia F).total}
    (φ : A ⟶ B) :
    (FiberedCategoryOver.Sets.toFunctor (forget F)).map φ =
      CategoryTheory.RelativeInertia.hom φ := rfl

/-- The set-fibred relative identity section preserves the underlying object. -/
@[simp]
theorem identitySection.obj (F : X ⟶ Y) (x : X.total) :
    ((FiberedCategoryOver.Sets.toFunctor (identitySection F)).obj x).obj = x := rfl

/-- The set-fibred relative identity section selects the identity automorphism. -/
@[simp]
theorem identitySection.aut (F : X ⟶ Y) (x : X.total) :
    ((FiberedCategoryOver.Sets.toFunctor (identitySection F)).obj x).aut = 1 := rfl

/-- The arrow underlying the image of a morphism under the relative identity section is the
original arrow. -/
@[simp]
theorem identitySection.hom
    (F : X ⟶ Y) {x y : X.total} (f : x ⟶ y) :
    CategoryTheory.RelativeInertia.hom
        ((FiberedCategoryOver.Sets.toFunctor (identitySection F)).map f) =
      f := rfl

/-- The forward morphism of the relative-inertia equivalence is forgetting. -/
@[simp]
theorem forget.equivalence.hom (F : X ⟶ Y) :
    (forget.equivalence F).hom = forget F := rfl

/-- The inverse morphism of the relative-inertia equivalence is the identity section. -/
@[simp]
theorem forget.equivalence.inv (F : X ⟶ Y) :
    (forget.equivalence F).inv = identitySection F := rfl

/-- The relative identity section is a right inverse to forgetting. -/
@[simp]
theorem identitySection.comp_forget (F : X ⟶ Y) :
    identitySection F ≫ forget F = 𝟙 X := rfl

/-- Strictly discrete fibres make relative-inertia forgetting a left inverse to the identity
section. -/
@[simp]
theorem forget.comp_identitySection (F : X ⟶ Y) :
    forget F ≫ identitySection F =
      𝟙 (FiberedCategoryOver.Sets.relativeInertia F) := by
  have h_aut (A : (FiberedCategoryOver.Sets.relativeInertia F).total) : A.aut = 1 := by
    apply Iso.ext
    apply X.p.map_injective
    change X.p.map A.aut.hom = X.p.map (𝟙 A.obj)
    rw [← FiberedCategoryOver.Sets.comm F]
    change Y.p.map ((FiberedCategoryOver.Sets.toFunctor F).map A.aut.hom) =
      Y.p.map ((FiberedCategoryOver.Sets.toFunctor F).map (𝟙 A.obj))
    simp only [CategoryTheory.RelativeInertia.mapAut_hom, Functor.map_id]
  apply Bicategory.InducedBicategory.hom_ext
  have h_ext {G H :
      (FiberedCategoryOver.Sets.relativeInertia F).toBasedCategory ⥤ᵇ
        (FiberedCategoryOver.Sets.relativeInertia F).toBasedCategory}
      (h : G.toFunctor = H.toFunctor) : G = H := by
    cases G
    cases H
    cases h
    rfl
  apply h_ext
  apply Functor.hext
  · intro A
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq (h_aut A).symm)
  · rintro ⟨⟨a, α⟩, ha⟩ ⟨⟨b, β⟩, hb⟩ φ
    have hα := h_aut ⟨⟨a, α⟩, ha⟩
    have hβ := h_aut ⟨⟨b, β⟩, hb⟩
    change α = 1 at hα
    change β = 1 at hβ
    subst α
    subst β
    rfl

end RelativeInertia
end FiberedCategoryOver.Sets
end CategoryTheory
