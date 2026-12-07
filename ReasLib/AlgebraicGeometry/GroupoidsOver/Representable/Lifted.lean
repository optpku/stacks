module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Representable.Lifted
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable

/-!
# Universe-resized representability over a scheme

This file is the algebraic-geometric facade for the common `sliceLift` owner.  The
ordinary `GroupoidsOver S` API remains the zero-capacity specialization; the declarations
below keep the total object and total Hom capacities independent without selecting a model
from an existence proposition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u w v

namespace AlgebraicGeometry

namespace GroupoidsOverOfSize

namespace Representability

universe uS wS vS

/- The shared owner is parameterized by the canonical slice, the chosen space model,
   its functorial map, and the comparison equivalence.  Consequently no representative
   is selected merely from an existence proposition. -/
abbrev RepresentsBaseChange {S : Scheme.{uS}}
    (slice : Over S → GroupoidsOverOfSize.{uS, wS, vS} S)
    (space : AlgebraicSpace S → GroupoidsOverOfSize.{uS, wS, vS} S)
    (map : ∀ {F G : AlgebraicSpace S}, (F ⟶ G) → (space F ⟶ space G))
    (comparison : ∀ U : Over S, space (AlgebraicSpace.ofOver U) ≌ slice U)
    {X Y : GroupoidsOverOfSize.{uS, wS, vS} S}
    (f : X ⟶ Y) {U : Over S} (y : slice U ⟶ Y) (Fy : AlgebraicSpace S)
    (fy : Fy ⟶ AlgebraicSpace.ofOver U) : Prop :=
  AlgebraicGeometry.GroupoidsOver.Representability.RepresentsBaseChange
    slice space map comparison f y Fy fy

abbrev relativelyRepresentableByAlgebraicSpaces {S : Scheme.{uS}}
    (slice : Over S → GroupoidsOverOfSize.{uS, wS, vS} S)
    (space : AlgebraicSpace S → GroupoidsOverOfSize.{uS, wS, vS} S)
    (map : ∀ {F G : AlgebraicSpace S}, (F ⟶ G) → (space F ⟶ space G))
    (comparison : ∀ U : Over S, space (AlgebraicSpace.ofOver U) ≌ slice U) :
    MorphismProperty (GroupoidsOverOfSize.{uS, wS, vS} S) :=
  AlgebraicGeometry.GroupoidsOver.Representability.relativelyRepresentableByAlgebraicSpaces
    slice space map comparison

abbrev HasProperty {S : Scheme.{uS}}
    (slice : Over S → GroupoidsOverOfSize.{uS, wS, vS} S)
    (space : AlgebraicSpace S → GroupoidsOverOfSize.{uS, wS, vS} S)
    (map : ∀ {F G : AlgebraicSpace S}, (F ⟶ G) → (space F ⟶ space G))
    (comparison : ∀ U : Over S, space (AlgebraicSpace.ofOver U) ≌ slice U)
    (P : MorphismProperty (AlgebraicSpace S))
    {X Y : GroupoidsOverOfSize.{uS, wS, vS} S} (f : X ⟶ Y) : Prop :=
  AlgebraicGeometry.GroupoidsOver.Representability.HasProperty
    slice space map comparison P f

end Representability

/- The canonical slice is the shared `sliceLift` construction. -/
abbrev sliceLift {S : Scheme.{u}} (U : Over S) :
    GroupoidsOverOfSize.{u, w, v} S :=
  FiberedCategoryOver.Groupoids.sliceLift.{u + 1, u, max w v, v} U

@[simp]
theorem sliceLift_p {S : Scheme.{u}} (U : Over S) :
    (sliceLift.{u, w, v} U).p =
      FiberedCategoryOver.Groupoids.sliceLift.projection.{u + 1, u, max w v, v} U := rfl

/- The same-owner representability predicate is inherited from the neutral owner. -/
abbrev IsRepresentable {S : Scheme.{u}} :
    ObjectProperty (GroupoidsOverOfSize.{u, w, v} S) :=
  FiberedCategoryOver.Groupoids.IsRepresentable.Lifted.{u + 1, u, max w v, v}

theorem IsRepresentable.ofEquivalence
    {S : Scheme.{u}} {X : GroupoidsOverOfSize.{u, w, v} S} {U : Over S}
    (e : X ≌ sliceLift.{u, w, v} U) : IsRepresentable X :=
  FiberedCategoryOver.Groupoids.IsRepresentable.Lifted.ofEquivalence.{u + 1, u, max w v, v} e

theorem IsRepresentable.iff_exists_equivalence
    {S : Scheme.{u}} (X : GroupoidsOverOfSize.{u, w, v} S) :
    IsRepresentable X ↔
      ∃ U : Over S, Nonempty (X ≌ sliceLift.{u, w, v} U) :=
  FiberedCategoryOver.Groupoids.IsRepresentable.Lifted.iff_exists_equivalence.{u + 1, u, max w v, v} X

theorem IsRepresentable.exists_equivalence
    {S : Scheme.{u}} {X : GroupoidsOverOfSize.{u, w, v} S}
    (hX : IsRepresentable X) :
    ∃ U : Over S, Nonempty (X ≌ sliceLift.{u, w, v} U) :=
  FiberedCategoryOver.Groupoids.IsRepresentable.Lifted.exists_equivalence.{u + 1, u, max w v, v} hX

theorem sliceLift.isRepresentable {S : Scheme.{u}} (U : Over S) :
    IsRepresentable (sliceLift.{u, w, v} U) :=
  FiberedCategoryOver.Groupoids.sliceLift.isRepresentable.{u + 1, u, max w v, v} U

end GroupoidsOverOfSize

end AlgebraicGeometry
