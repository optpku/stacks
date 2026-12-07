module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.ZeroDimensional
public import ReasLib.RingTheory.KrullDimension.Prime

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

/-- For a canonical dualizing complex over a Noetherian commutative ring, localization of its
cohomology at a minimal prime is nontrivial in exactly one integer degree.

The explicit canonical closed presentation identifies the selected internal Hom with standard
module `RHom` in both variables and the tensor unit with the regular degree-zero object. -/
theorem existsUnique_localizedCohomology_nontrivial
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A))
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalDualizingComplex C)
    (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A) :
    ∃! i : ℤ,
      Nontrivial
        (LocalizedModule.AtPrime p.asIdeal
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj ω)) := sorry

end CategoryTheory.DerivedCategory.IsDualizingComplex
