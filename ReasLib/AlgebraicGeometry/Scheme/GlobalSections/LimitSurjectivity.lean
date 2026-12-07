module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Surjective projections from compatible global sections

These definitions apply to any diagram of schemes. Neither affineness nor
directedness nor a nonempty index category is needed. Diagrams on other sites
specialize them by composition with the relevant functor to schemes.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme.GlobalSections

/-- A family of global sections is compatible if pullback along every arrow
of the diagram gives the section at its source. -/
def IsCompatibleFamily {J : Type v} [Category.{w} J] (D : J ⥤ Scheme.{u})
    (s : (j : J) → Γ(D.obj j, ⊤)) : Prop :=
  ∀ {j k : J} (f : j ⟶ k), (D.map f).appTop (s k) = s j

/-- The type of compatible families of global sections of a scheme diagram. -/
def CompatibleFamily {J : Type v} [Category.{w} J] (D : J ⥤ Scheme.{u}) :=
  {s : (j : J) → Γ(D.obj j, ⊤) // IsCompatibleFamily D s}

/-- The projection of a compatible family to its section at one stage. -/
def eval {J : Type v} [Category.{w} J] (D : J ⥤ Scheme.{u}) (i : J) :
    CompatibleFamily D → Γ(D.obj i, ⊤) :=
  fun s => s.val i

/-- Every section at every stage extends to a compatible family. -/
def IsSurjectiveLimit {J : Type v} [Category.{w} J] (D : J ⥤ Scheme.{u}) : Prop :=
  ∀ (i : J) (x : Γ(D.obj i, ⊤)),
    ∃ s : (j : J) → Γ(D.obj j, ⊤), IsCompatibleFamily D s ∧ s i = x

/-- Expand the compatible-family criterion, including all transition arrows. -/
theorem isSurjectiveLimit_iff {J : Type v} [Category.{w} J] (D : J ⥤ Scheme.{u}) :
    IsSurjectiveLimit D ↔
      ∀ (i : J) (x : Γ(D.obj i, ⊤)),
        ∃ s : (j : J) → Γ(D.obj j, ⊤),
          (∀ {j k : J} (f : j ⟶ k), (D.map f).appTop (s k) = s j) ∧ s i = x :=
  Iff.rfl

/-- The compatible-family criterion says exactly that each projection is surjective. -/
theorem isSurjectiveLimit_iff_surjective_eval {J : Type v} [Category.{w} J]
    (D : J ⥤ Scheme.{u}) :
    IsSurjectiveLimit D ↔ ∀ i : J, Function.Surjective (eval D i) := by
  constructor
  · intro h i x
    obtain ⟨s, hs, hx⟩ := h i x
    exact ⟨⟨s, hs⟩, hx⟩
  · intro h i x
    obtain ⟨s, hs⟩ := h i x
    exact ⟨s.val, s.property, hs⟩

/-- For a diagram over a base, forgetting the structure maps recovers precisely
the criterion expressed using the underlying schemes and morphisms. -/
theorem isSurjectiveLimit_over_iff {S : Scheme.{u}} {J : Type v} [Category.{w} J]
    (D : J ⥤ Over S) :
    IsSurjectiveLimit (D ⋙ Over.forget S) ↔
      ∀ (i : J) (x : Γ((D.obj i).left, ⊤)),
        ∃ s : (j : J) → Γ((D.obj j).left, ⊤),
          (∀ {j k : J} (f : j ⟶ k), (D.map f).left.appTop (s k) = s j) ∧ s i = x :=
  Iff.rfl

end AlgebraicGeometry.Scheme.GlobalSections
