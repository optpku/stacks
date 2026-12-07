module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.FieldProperty
public import ReasLib.RingTheory.RingHom.Fiber.Local

@[expose] public section

/-!
# Local criteria for properties of fibers

@stack 0BK8

A local field-algebra property can be tested on fiber algebras, on all prime-local fiber rings,
or on all fibers of the maps localized at maximal ideals of the target.
-/

universe u

namespace FieldAlgebraProperty

/-- For a ring map with Noetherian target, an isomorphism-invariant local field-algebra
property on every fiber is equivalent to its prime-local formulation and to holding on
every fiber of each map `R_{m ∩ R} → A_m` for a maximal ideal `m` of `A`.
The last condition includes all primes of `R_{m ∩ R}`, not just its closed point. -/
@[stacks 0BK8 "local criterion for fiber properties"]
theorem fiber_tfae (P : FieldAlgebraProperty.{u, u}) [P.RespectsIso] [P.IsLocal]
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing A] :
    ([ ∀ p : PrimeSpectrum R, P p.asIdeal.ResidueField (p.asIdeal.Fiber A)
      , ∀ q : PrimeSpectrum A,
          P (q.asIdeal.under R).ResidueField (fiberLocalRingAt R A q)
      , ∀ m : MaximalSpectrum A,
          letI : Algebra (Localization.AtPrime (m.toPrimeSpectrum.asIdeal.under R))
              (Localization.AtPrime m.toPrimeSpectrum.asIdeal) :=
            (Localization.localRingHom (m.toPrimeSpectrum.asIdeal.under R)
              m.toPrimeSpectrum.asIdeal (algebraMap R A) rfl).toAlgebra
          ∀ p : PrimeSpectrum (Localization.AtPrime (m.toPrimeSpectrum.asIdeal.under R)),
            P p.asIdeal.ResidueField
              (p.asIdeal.Fiber (Localization.AtPrime m.toPrimeSpectrum.asIdeal))
      ] : List Prop).TFAE := sorry

end FieldAlgebraProperty
