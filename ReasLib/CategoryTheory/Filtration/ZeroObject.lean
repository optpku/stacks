module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.ZeroMorphisms

/-!
# Zero Object in Filtered Objects

When the ambient category has a zero object, the category of filtered objects inherits one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

namespace DecreasingFilteredObject

/-- The canonical zero filtered object is a zero object. -/
theorem isZero_zeroObject : IsZero (zeroObject : DecreasingFilteredObject C) := by
  rw [IsZero.iff_id_eq_zero]
  apply Hom.ext
  exact (isZero_zero C).eq_of_src _ _

/-- The canonical zero filtered object has a finite filtration. -/
@[stacks 015S]
theorem isFinite_zero : (0 : DecreasingFilteredObject C).IsFinite := by
  let e : (0 : DecreasingFilteredObject C) ≅ zeroObject :=
    (isZero_zero (DecreasingFilteredObject C)).iso isZero_zeroObject
  have hZ : IsZero (0 : DecreasingFilteredObject C).obj :=
    IsZero.of_iso (isZero_zero C) (forget.mapIso e)
  letI := Subobject.subsingleton_of_isZero hZ
  exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Finite filtered objects contain a zero object, so their full subcategory has a canonical zero
object. -/
@[stacks 015S]
instance isFinite_containsZero :
    ObjectProperty.ContainsZero (DecreasingFilteredObject.IsFinite : ObjectProperty (DecreasingFilteredObject C)) where
  exists_zero := ⟨0, isZero_zero _, isFinite_zero⟩

end DecreasingFilteredObject

end CategoryTheory
