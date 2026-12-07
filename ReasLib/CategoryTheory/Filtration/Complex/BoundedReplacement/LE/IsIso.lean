module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.LE.Functor

/-!
# Isomorphism transport for good upper truncation

The universal lift construction sends an isomorphism of filtered complexes to an isomorphism of
the truncated map and of every degree component.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.FilteredComplex.TruncLE

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : FilteredComplex A}

/-- The good upper-truncation map is an isomorphism when its input map is. -/
@[stacks 05S5 "isomorphism of good upper truncation maps"]
noncomputable instance map_isIso (f : K ⟶ L) (b : ℤ) [IsIso f] :
    IsIso (map f b) :=
  inferInstanceAs (IsIso ((functor (A := A) b).map f))

end CategoryTheory.FilteredComplex.TruncLE
