module

public import ReasLib.Topology.Sheaves.Basis.Comparison
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace TopCat.Presheaf

universe u v

variable {X : TopCat.{v}}

/- The stalk map of a morphism of CommRing-valued presheaves is an isomorphism when its
components on a topological basis are isomorphisms. -/
theorem stalkFunctor_map_isIso_of_isBasis
    {B : Set (Opens X)} (hB : Opens.IsBasis B)
    {F G : X.Presheaf CommRingCat} (α : F ⟶ G)
    (hα : ∀ U ∈ B, IsIso (α.app (op U))) (x : X) :
    IsIso ((stalkFunctor CommRingCat x).map α) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply stalkFunctor_map_injective_of_isBasis hB
    intro U hU
    letI := hα U hU
    exact (ConcreteCategory.bijective_of_isIso (α.app (op U))).1
  · intro t
    obtain ⟨U, hxU, hU, t, rfl⟩ := exists_mem_germ_eq_of_isBasis hB G x t
    letI := hα U hU
    have hbij : Function.Bijective (α.app (op U)) :=
      ConcreteCategory.bijective_of_isIso (α.app (op U))
    obtain ⟨s, rfl⟩ := hbij.2 t
    exact ⟨_, stalkFunctor_map_germ_apply U x hxU α s⟩

end TopCat.Presheaf

