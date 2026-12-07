module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

universe u

namespace PrimeSpectrum

/-- Compatibility alias for the inverse of mathlib's canonical correspondence. -/
@[deprecated "Use (minimalPrimes.equivIrreducibleComponents R).toEquiv.symm instead."
  (since := "2026-11-19")]
noncomputable abbrev irreducibleComponentsEquivMinimalPrimes (R : Type u) [CommSemiring R] :
    irreducibleComponents (PrimeSpectrum R) ≃ minimalPrimes R :=
  (minimalPrimes.equivIrreducibleComponents R).toEquiv.symm

end PrimeSpectrum
