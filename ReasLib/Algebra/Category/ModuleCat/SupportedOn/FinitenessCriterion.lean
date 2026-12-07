module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Finiteness
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Annihilator
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

/-- For a finite module over a Noetherian ring admitting an intrinsic dualizing complex,
cohomology supported on a specialization-stable subset `T` is finite through
degree `s` exactly when the localized depth-plus-quotient-dimension inequality
holds along every prime chain from outside `T` into `T`. -/
theorem cohomology_finite_iff_depth_add_quotientDim
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (hdual : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsDualizing)
    (T : Set (PrimeSpectrum A)) (hT : StableUnderSpecialization T) (s : ℕ)
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    (∀ i : ℕ, i ≤ s →
      Module.Finite A
        (cohomology T (ModuleCat.single0 (ModuleCat.of A M)) (i : ℤ))) ↔
      ∀ p q : PrimeSpectrum A,
        p ∉ T → q ∈ T → p.asIdeal ≤ q.asIdeal →
          (.some (s : ℕ∞) : WithBot ℕ∞) <
            (.some (moduleDepth (Localization.AtPrime p.asIdeal)
              (LocalizedModule.AtPrime p.asIdeal M)) : WithBot ℕ∞) +
                ringKrullDim (p.asIdeal.quotientAtPrime q) := sorry

end CategoryTheory.ModuleCat.SupportedOn
