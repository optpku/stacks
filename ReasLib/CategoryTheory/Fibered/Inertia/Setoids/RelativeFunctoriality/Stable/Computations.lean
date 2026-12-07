module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.RelativeFunctoriality.Stable.Construction
import Mathlib.Tactic.CrossRefAttribute

/-! Stable-universe setoid-fibred relative inertia computations. -/
@[expose] public section
universe u v vS w
namespace CategoryTheory
open BasedCategory BasedFunctor
namespace FiberedCategoryOver.Setoids
open scoped Bicategory
variable {C : Type u} [Category.{v} C]
namespace RelativeInertia
variable {X Y : FiberedCategoryOver.Setoids.{u, v, max w vS, vS} C}

/-- The underlying based functor of setoid-fibred relative-inertia forgetting is the neutral
based forgetful map. -/
@[simp]
theorem forget.toBasedFunctor (F : X ⟶ Y) :
    FiberedCategoryOver.Setoids.toBasedFunctor (forget F) =
      BasedCategory.RelativeInertia.forget
        (FiberedCategoryOver.Setoids.toBasedFunctor F) := rfl


/-- The total functor of setoid-fibred relative-inertia forgetting is the neutral forgetful
functor. -/
@[simp]
theorem forget.toFunctor (F : X ⟶ Y) :
    FiberedCategoryOver.Setoids.toFunctor (forget F) =
      CategoryTheory.RelativeInertia.forget
        (FiberedCategoryOver.Setoids.toFunctor F) := rfl



/-- The underlying based functor of the setoid-fibred relative identity section is the neutral
based section. -/
@[simp]
theorem identitySection.toBasedFunctor (F : X ⟶ Y) :
    FiberedCategoryOver.Setoids.toBasedFunctor (identitySection F) =
      BasedCategory.RelativeInertia.identitySection
        (FiberedCategoryOver.Setoids.toBasedFunctor F) := rfl


/-- The total functor of the setoid-fibred relative identity section is the neutral section. -/
@[simp]
theorem identitySection.toFunctor (F : X ⟶ Y) :
    FiberedCategoryOver.Setoids.toFunctor (identitySection F) =
      CategoryTheory.RelativeInertia.identitySection
        (FiberedCategoryOver.Setoids.toFunctor F) := rfl




/-- Forgetting a setoid-fibred relative-inertia object returns its underlying source object. -/
@[simp]
theorem forget.obj
    (F : X ⟶ Y)
    (A : (FiberedCategoryOver.Setoids.relativeInertia F).total) :
    (FiberedCategoryOver.Setoids.toFunctor (forget F)).obj A = A.obj := rfl

/-- Forgetting a setoid-fibred relative-inertia morphism returns its underlying source arrow. -/
@[simp]
theorem forget.map
    (F : X ⟶ Y)
    {A B : (FiberedCategoryOver.Setoids.relativeInertia F).total}
    (φ : A ⟶ B) :
    (FiberedCategoryOver.Setoids.toFunctor (forget F)).map φ =
      CategoryTheory.RelativeInertia.hom φ := rfl

/-- The setoid-fibred relative identity section preserves the underlying object. -/
@[simp]
theorem identitySection.obj (F : X ⟶ Y) (x : X.total) :
    ((FiberedCategoryOver.Setoids.toFunctor (identitySection F)).obj x).obj = x := rfl

/-- The setoid-fibred relative identity section selects the identity automorphism. -/
@[simp]
theorem identitySection.aut (F : X ⟶ Y) (x : X.total) :
    ((FiberedCategoryOver.Setoids.toFunctor (identitySection F)).obj x).aut = 1 := rfl

/-- The arrow underlying the image of a morphism under the relative identity section is the
original arrow. -/
@[simp]
theorem identitySection.hom
    (F : X ⟶ Y) {x y : X.total} (f : x ⟶ y) :
    CategoryTheory.RelativeInertia.hom
        ((FiberedCategoryOver.Setoids.toFunctor (identitySection F)).map f) =
      f := rfl

/-- The relative identity section is a right inverse to relative-inertia forgetting. -/
@[simp]
theorem identitySection.comp_forget (F : X ⟶ Y) :
    identitySection F ≫ forget F = 𝟙 X := rfl

/-- Thin source fibres make the relative identity section also a left inverse to
relative-inertia forgetting. -/
@[simp]
theorem forget.comp_identitySection (F : X ⟶ Y) :
    forget F ≫ identitySection F =
      𝟙 (FiberedCategoryOver.Setoids.relativeInertia F) := by
  letI : X.p.Faithful := X.2.toFaithful
  letI : (FiberedCategoryOver.Setoids.toFunctor F).Faithful :=
    Functor.Faithful.of_comp_eq (FiberedCategoryOver.Setoids.comm F)
  have hAut (A : CategoryTheory.RelativeInertia (FiberedCategoryOver.Setoids.toFunctor F)) :
      A.aut = 1 := by
    apply Iso.ext
    apply (FiberedCategoryOver.Setoids.toFunctor F).map_injective
    exact (congrArg Iso.hom A.2).trans
      ((FiberedCategoryOver.Setoids.toFunctor F).map_id A.obj).symm
  have hobj (A : CategoryTheory.RelativeInertia (FiberedCategoryOver.Setoids.toFunctor F)) :
      CategoryTheory.RelativeInertia.identitySection.obj
        (FiberedCategoryOver.Setoids.toFunctor F) A.obj = A := by
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq (hAut A).symm)
  have hfun :
      CategoryTheory.RelativeInertia.forget (FiberedCategoryOver.Setoids.toFunctor F) ⋙
          CategoryTheory.RelativeInertia.identitySection
            (FiberedCategoryOver.Setoids.toFunctor F) =
        𝟭 (CategoryTheory.RelativeInertia (FiberedCategoryOver.Setoids.toFunctor F)) := by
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
      (fun G : BasedFunctor
        (BasedCategory.relativeInertia (FiberedCategoryOver.Setoids.toBasedFunctor F))
        (BasedCategory.relativeInertia (FiberedCategoryOver.Setoids.toBasedFunctor F)) ↦
        G.toFunctor) := by
    intro G H h
    cases G
    cases H
    cases h
    rfl
  exact hinj hfun



/-- The forward morphism of the setoid relative-inertia equivalence forgets the selected
automorphism. -/
@[simp]
theorem forget.equivalence.hom (F : X ⟶ Y) :
    (forget.equivalence F).hom = forget F := rfl


/-- The inverse morphism of the setoid relative-inertia equivalence is the identity section. -/
@[simp]
theorem forget.equivalence.inv (F : X ⟶ Y) :
    (forget.equivalence F).inv = identitySection F := rfl


end RelativeInertia
end FiberedCategoryOver.Setoids
end CategoryTheory



