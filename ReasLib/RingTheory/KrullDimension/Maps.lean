module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.KrullDimension.Maps

@[expose] public section

/-!
# Krull dimension under maps of spectra

This leaf transports the topological dimension comparison for a surjective
spectral map that lifts specializations or generalizations to the associated
ring-theoretic Krull dimensions.

@stack 00OH
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A ring map whose map on prime spectra is surjective and lifts one
direction of specialization does not decrease Krull dimension. -/
@[stacks 00OH "Krull dimension under a surjective spectral map"]
theorem ringKrullDim_le_of_comap_surjective_of_specializing_or_generalizing
    (f : R →+* S) (h_surjective : Function.Surjective (PrimeSpectrum.comap f))
    (h_lift : SpecializingMap (PrimeSpectrum.comap f) ∨
      GeneralizingMap (PrimeSpectrum.comap f)) :
    ringKrullDim R ≤ ringKrullDim S := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R,
    ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S]
  exact (PrimeSpectrum.continuous_comap f).topologicalKrullDim_le_of_surjective_of_specializing_or_generalizingMap
      h_surjective h_lift

/-- The going-up case of the ring-theoretic Krull-dimension comparison. -/
@[stacks 00OH "going-up case"]
theorem ringKrullDim_le_of_comap_surjective_of_specializing
    (f : R →+* S) (h_surjective : Function.Surjective (PrimeSpectrum.comap f))
    (h_specializing : SpecializingMap (PrimeSpectrum.comap f)) :
    ringKrullDim R ≤ ringKrullDim S :=
  ringKrullDim_le_of_comap_surjective_of_specializing_or_generalizing
    f h_surjective (Or.inl h_specializing)

/-- The going-down case of the ring-theoretic Krull-dimension comparison. -/
@[stacks 00OH "going-down case"]
theorem ringKrullDim_le_of_comap_surjective_of_generalizing
    (f : R →+* S) (h_surjective : Function.Surjective (PrimeSpectrum.comap f))
    (h_generalizing : GeneralizingMap (PrimeSpectrum.comap f)) :
    ringKrullDim R ≤ ringKrullDim S :=
  ringKrullDim_le_of_comap_surjective_of_specializing_or_generalizing
    f h_surjective (Or.inr h_generalizing)

end RingHom
