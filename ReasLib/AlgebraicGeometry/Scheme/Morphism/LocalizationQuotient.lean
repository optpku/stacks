module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.LocalizationQuotientCoprod

noncomputable section

variable (A : Type u) [CommRing A] (p : Ideal A) [p.IsPrime]

/-- The coproduct of the spectra of a ring localized at a prime and its quotient
by that prime. -/
def source : Scheme.{u} :=
  Spec (CommRingCat.of (Localization.AtPrime p)) ⨿ Spec (CommRingCat.of (A ⧸ p))

/-- The morphism from the localization-quotient coproduct to the spectrum of the
ring, induced by the localization and quotient ring maps. -/
def hom : source A p ⟶ Spec (CommRingCat.of A) :=
  coprod.desc
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.AtPrime p))))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p)))

/-- The localization-quotient coproduct morphism of a valuation ring at a prime
is universally submersive (Stacks, Section 0EU8). The prime need not be distinct
from the minimal or maximal ideal; those restrictions are only needed for the
failure of the V covering property. -/
instance universallySubmersive [IsDomain A] [ValuationRing A] :
    UniversallySubmersive (hom A p) := sorry

end

end AlgebraicGeometry.LocalizationQuotientCoprod
