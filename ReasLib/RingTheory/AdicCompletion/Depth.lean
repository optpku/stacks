module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic

@[expose] public section

open CategoryTheory
open scoped ENat

universe u v

namespace AdicCompletion

/-- For nested primes of an adic completion lying over nested primes of the original ring,
completion does not decrease the depth of the localized finite module for a ring admitting
an intrinsic dualizing complex, defined using the actual scalar action and shifted
endomorphisms. -/
theorem moduleDepth_atPrime_le
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (I : Ideal A)
    (hdual : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsDualizing)
    (p q : PrimeSpectrum A) (p' q' : PrimeSpectrum (AdicCompletion I A))
    (h_pq : p.asIdeal ≤ q.asIdeal) (h_pq' : p'.asIdeal ≤ q'.asIdeal)
    (h_closed : I.map (algebraMap A (AdicCompletion I A)) ≤ q'.asIdeal)
    (h_p : PrimeSpectrum.comap (algebraMap A (AdicCompletion I A)) p' = p)
    (h_q : PrimeSpectrum.comap (algebraMap A (AdicCompletion I A)) q' = q) :
    moduleDepth (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal M) ≤
      moduleDepth (Localization.AtPrime p'.asIdeal)
        (LocalizedModule.AtPrime p'.asIdeal (AdicCompletion I M)) := sorry

/-- The depth at the smaller prime plus the dimension of the localized quotient at the larger
prime is unchanged by adic completion for a ring admitting an intrinsic dualizing complex.
The intrinsic predicate uses the actual scalar action and shifted endomorphisms, independently
of any selected monoidal or closed structure on the derived category. -/
theorem moduleDepth_atPrime_add_quotientDim_eq
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (I : Ideal A)
    (hdual : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsDualizing)
    (p q : PrimeSpectrum A) (p' q' : PrimeSpectrum (AdicCompletion I A))
    (h_pq : p.asIdeal ≤ q.asIdeal) (h_pq' : p'.asIdeal ≤ q'.asIdeal)
    (h_closed : I.map (algebraMap A (AdicCompletion I A)) ≤ q'.asIdeal)
    (h_p : PrimeSpectrum.comap (algebraMap A (AdicCompletion I A)) p' = p)
    (h_q : PrimeSpectrum.comap (algebraMap A (AdicCompletion I A)) q' = q) :
    (.some (moduleDepth (Localization.AtPrime p'.asIdeal)
        (LocalizedModule.AtPrime p'.asIdeal (AdicCompletion I M))) : WithBot ℕ∞) +
        ringKrullDim (p'.asIdeal.quotientAtPrime q') =
      (.some (moduleDepth (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal M)) : WithBot ℕ∞) +
        ringKrullDim (p.asIdeal.quotientAtPrime q) := sorry

end AdicCompletion
