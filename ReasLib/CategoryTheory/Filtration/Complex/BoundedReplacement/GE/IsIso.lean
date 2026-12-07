module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.GE.Functor

/-!
# Isomorphism transport for good lower truncation

The universal descent construction sends an isomorphism of filtered complexes to an isomorphism
of its truncated map and of every degree component.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.FilteredComplex.TruncGE

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : FilteredComplex A}

/-- The good lower-truncation map is an isomorphism when its input map is. -/
@[stacks 05S5 "isomorphism of good lower truncation maps"]
noncomputable instance map_isIso (f : K ⟶ L) (a : ℤ) [IsIso f] :
    IsIso (map f a) :=
  inferInstanceAs (IsIso ((functor (A := A) a).map f))

end CategoryTheory.FilteredComplex.TruncGE
