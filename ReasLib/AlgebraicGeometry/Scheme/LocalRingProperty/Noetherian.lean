module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Basic

/-!
# Local ring properties implying local Noetherianity

An affine-local ring property implies local Noetherianity as soon as it implies
Noetherianity for each ring. No locality assumption on the ring property is needed.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.HasRingPropertyLocally

/-- A scheme with ring property `P` locally is locally Noetherian if every ring
with property `P` is Noetherian. The predicate is an explicit argument, and this
theorem is not registered as a generic instance. -/
theorem isLocallyNoetherian (X : Scheme.{u}) (P : CommRingCat.{u} → Prop)
    [hX : X.HasRingPropertyLocally P]
    (hP : ∀ A : CommRingCat.{u}, P A → IsNoetherianRing A) :
    IsLocallyNoetherian X := by
  let U : X → X.affineOpens := fun x ↦ Classical.choose (hX.out x)
  have hU_mem : ∀ x : X, x ∈ ((U x : X.affineOpens) : X.Opens) := fun x ↦
    (Classical.choose_spec (hX.out x)).1
  have hU_property : ∀ x : X, P (Γ(X, ((U x : X.affineOpens) : X.Opens))) :=
    fun x ↦ (Classical.choose_spec (hX.out x)).2
  have hU_cover : ⨆ x, ((U x : X.affineOpens) : X.Opens) = ⊤ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, hU_mem x⟩
  have hU_noetherian :
      ∀ x, IsNoetherianRing ↑Γ(X, ((U x : X.affineOpens) : X.Opens)) := by
    intro x
    exact hP _ (hU_property x)
  exact AlgebraicGeometry.isLocallyNoetherian_of_affine_cover hU_cover hU_noetherian

end AlgebraicGeometry.Scheme.HasRingPropertyLocally
