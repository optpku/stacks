module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Universal closedness and the valuative criterion

This leaf exposes the existence consequence of the valuative criterion as a directly reusable
theorem. The full characterization remains owned by mathlib.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A universally closed morphism satisfies the existence part of the valuative criterion. -/
theorem UniversallyClosed.valuativeCriterion
    (f : X ⟶ Y) [UniversallyClosed f] :
    ValuativeCriterion.Existence f := by
  have h : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  exact h.1

end AlgebraicGeometry
