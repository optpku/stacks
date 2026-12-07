module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section

/-!
# Minimal primes of scheme stalks

This leaf records the finiteness of the minimal primes of local rings on a
scheme with finitely many irreducible components on quasi-compact opens.
-/

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The local ring at any point has finitely many minimal primes when every
quasi-compact open has finitely many irreducible components. -/
theorem stalk_finite_minimalPrimes (X : Scheme.{u})
    [HasFiniteIrreducibleComponentsOnCompactOpens X] (x : X) :
    (minimalPrimes (X.presheaf.stalk x)).Finite := by
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  let P := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) P :=
    hU.isLocalization_stalk ⟨x, hx⟩
  have hfinite := affineOpen_sections_finite_minimalPrimes (X := X) ⟨U, hU⟩
  change ((⊥ : Ideal (X.presheaf.stalk x)).minimalPrimes).Finite
  rw [← Ideal.map_bot (f := algebraMap Γ(X, U) (X.presheaf.stalk x)),
    IsLocalization.minimalPrimes_map P.primeCompl]
  apply hfinite.preimage
  intro I hI J hJ h
  exact (IsLocalization.map_under P.primeCompl (X.presheaf.stalk x) I).symm.trans
    ((congrArg (Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x))) h).trans
      (IsLocalization.map_under P.primeCompl (X.presheaf.stalk x) J))

end AlgebraicGeometry.Scheme
