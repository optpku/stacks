module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Etale.Essential
public import ReasLib.RingTheory.KrullDimension.Maps
public import ReasLib.RingTheory.KrullDimension.QuasiFinite

@[expose] public section

/-!
# Local Krull dimension for etale maps

@stack 07QP

This leaf specializes the faithfully-flat and quasi-finite comparison API to
an etale algebra map.
-/

universe u v

namespace Algebra.Etale

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.Etale A B]

/-- An etale map preserves the Krull dimension of localizations at a prime and its
contraction. -/
@[stacks 07QP "etale local Krull-dimension invariance"]
theorem ringKrullDim_localizationAtPrime_eq
    (q : Ideal B) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime (q.under A)) =
      ringKrullDim (Localization.AtPrime q) := sorry

end Algebra.Etale

namespace RingHom.EssEtale

/-- An essentially étale local homomorphism between Noetherian local rings preserves
Krull dimension. This is the notion of an étale homomorphism of local rings in
Stacks, Definition 0258; finite presentation of the homomorphism is not required. -/
@[stacks 039S]
theorem ringKrullDim_eq
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    {f : A →+* B} [IsLocalHom f] (hf : f.EssEtale) :
    ringKrullDim A = ringKrullDim B := sorry

end RingHom.EssEtale

namespace RingHom.Etale

/-- The finitely presented specialization of `RingHom.EssEtale.ringKrullDim_eq`. -/
theorem ringKrullDim_eq
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    {f : A →+* B} [IsLocalHom f] (hf : f.Etale) :
    ringKrullDim A = ringKrullDim B :=
  (RingHom.EssEtale.of_etale hf).ringKrullDim_eq

end RingHom.Etale
