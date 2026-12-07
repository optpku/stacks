module

public import Mathlib.RingTheory.Unramified.LocalRing

@[expose] public section

universe u v

/-- For an essentially finite type local algebra of Noetherian local rings, formal
unramifiedness is equivalent to equality of the extended maximal ideal with the target
maximal ideal and a finite-dimensional separable extension of residue fields. -/
theorem Algebra.FormallyUnramified.iff_localRingConditions
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalHom (algebraMap A B)] [Algebra.EssFiniteType A B] :
    Algebra.FormallyUnramified A B ↔
      (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B ∧
        (FiniteDimensional (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) ∧
          Algebra.IsSeparable (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)) := by
  constructor
  · intro h
    letI := h
    exact ⟨(Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.mp h).2,
      inferInstance, inferInstance⟩
  · rintro ⟨h, _, hsep⟩
    exact Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.mpr ⟨hsep, h⟩

end
