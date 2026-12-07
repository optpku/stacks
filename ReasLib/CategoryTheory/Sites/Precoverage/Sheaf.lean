module

public import Mathlib.CategoryTheory.Sites.Precoverage
public import ReasLib.CategoryTheory.Sites.EqualizerSheafCondition

@[expose] public section

open CategoryTheory.Limits

namespace CategoryTheory.Precoverage

/-- A Type-valued presheaf satisfies the sheaf condition for a precoverage when the
canonical restriction fork of every selected covering family is an equalizer.
The value and index universes are independent of the category universes; the index type
must be small in the value universe so that the products exist there. Only the pairwise
pullbacks of the family are required, rather than pullbacks for the whole precoverage. -/
def IsSheafOfTypes.{u, v, w, t} {C : Type u} [Category.{v} C]
    (J : Precoverage C) (P : Cᵒᵖ ⥤ Type w) : Prop :=
  ∀ {B : C} {I : Type t} [Small.{w} I]
    (X : I → C) (π : (i : I) → X i ⟶ B)
    [(Presieve.ofArrows X π).HasPairwisePullbacks],
    Presieve.ofArrows X π ∈ J B →
      Nonempty (IsLimit (Equalizer.Presieve.Arrows.fork P X π))

/-- For Type-valued presheaves in the aligned universe, the equalizer condition on every
selected covering family is equivalent to the sheaf condition for every covering presieve. -/
theorem isSheafOfTypes_iff_isSheafFor.{u, v} {C : Type u} [Category.{v} C]
    (J : Precoverage C) [J.HasPullbacks] (P : Cᵒᵖ ⥤ Type (max u v)) :
    IsSheafOfTypes.{u, v, max u v, max u v} J P ↔
      ∀ {B : C} (R : Presieve B), R ∈ J B → R.IsSheafFor P := by
  constructor
  · intro h B R hR
    obtain ⟨I, X, π, rfl⟩ := R.exists_eq_ofArrows
    letI := J.hasPairwisePullbacks_of_mem hR
    exact (Equalizer.Presieve.Arrows.sheaf_condition P X π).mpr (h X π hR)
  · intro h B I _ X π _ hR
    exact (Equalizer.Presieve.Arrows.sheaf_condition P X π).mp (h _ hR)

end CategoryTheory.Precoverage
