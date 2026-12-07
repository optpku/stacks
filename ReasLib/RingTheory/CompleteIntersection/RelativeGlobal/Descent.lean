module

public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic

/-!
# Finite-type models of relative global complete intersections

This leaf is the fixed-`ℤ` subalgebra bridge from general descent results to
displayed relative global complete intersection quotients. It retains the
relations whose coefficients must descend.

@stack 00SU
-/

@[expose] public section

universe u

namespace Algebra.IsRelativeGlobalCompleteIntersection

variable {R : Type u} [CommRing R]

/-- A displayed relative global complete intersection presentation descends,
together with its relations, to a finite-type `ℤ`-subalgebra of the coefficient
ring, with the descended presentation still a relative global complete
intersection. -/
@[stacks 00SU]
theorem exists_finiteType_model
    {n c : ℕ} {f : Fin c → MvPolynomial (Fin n) R}
    (h : (Algebra.Presentation.naive (v := f)).IsRelativeGlobalCompleteIntersection) :
    ∃ (R₀ : Subalgebra ℤ R) (f₀ : Fin c → MvPolynomial (Fin n) R₀),
      Algebra.FiniteType ℤ R₀ ∧
        (∀ i, MvPolynomial.map R₀.val (f₀ i) = f i) ∧
          (Algebra.Presentation.naive (v := f₀)).IsRelativeGlobalCompleteIntersection := sorry

end Algebra.IsRelativeGlobalCompleteIntersection
