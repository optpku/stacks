module

public import ReasLib.RingTheory.Catenary.Universally
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.Algebra.Algebra.Shrink

/-!
# Universal catenarity of fields

This module owns the canonical universal-catenarity instance for fields.
-/

@[expose] public section

universe u v

/-- Every field is universally catenary. -/
@[stacks 00NM "field specialization"]
instance instUniversallyCatenaryRingOfField {K : Type u} [Field K] :
    UniversallyCatenaryRing K := sorry

namespace IsCatenaryRing

/-- Every finite type algebra over a field is catenary, in any target universe. -/
theorem of_finiteType_over_field (k : Type u) [Field k] (A : Type v) [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] : IsCatenaryRing A := by
  exact _root_.catenary_of_finiteType (R := k) (A := A)

end IsCatenaryRing
