module

public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Unramified.Locus
public import ReasLib.RingTheory.Kaehler.Fiber
public import ReasLib.RingTheory.Module.Support.Fiber
public import ReasLib.RingTheory.Unramified.Basic

/-!
# Kähler criteria for unramified points

The canonical local owner is `Algebra.IsUnramifiedAt`.  This leaf exposes the
Kähler-differential criteria at that owner and only then provides the
source-facing `UnramifiedAt` and `GUnramifiedAt` bridges. The underlying fiber
comparison is owned independently by `ReasLib.RingTheory.Kaehler.Fiber`.

@stack 00UV
-/

@[expose] public section

universe u v

namespace Algebra

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]

private theorem subsingleton_localizedModule_iff_fiber
    {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (q : Ideal A) [q.IsPrime] :
    Subsingleton (LocalizedModule.AtPrime q M) ↔ Subsingleton (q.Fiber M) := by
  rw [← Module.notMem_support_iff (p := ⟨q, inferInstance⟩),
    ← not_nontrivial_iff_subsingleton,
    ← Module.mem_support_iff_nontrivial_residueField_tensorProduct (p := ⟨q, inferInstance⟩)]

namespace IsUnramifiedAt

/-- The canonical pointwise unramified predicate is equivalent to vanishing of
the localized module of Kähler differentials. -/
@[stacks 00UV "localized Kähler criterion for an unramified point"]
theorem iff_subsingleton_localizedKaehler (q : Ideal S) [q.IsPrime] :
    IsUnramifiedAt R q ↔
      Subsingleton (LocalizedModule.AtPrime q Ω[S⁄R]) := by
  let e := IsLocalizedModule.iso q.primeCompl
    (KaehlerDifferential.map R R S (Localization.AtPrime q))
  exact (Algebra.formallyUnramified_iff R (Localization.AtPrime q)).trans
    e.subsingleton_congr.symm

/-- For a finite Kähler module, vanishing of the residue-field Kähler fiber
is equivalent to the canonical pointwise unramified predicate. -/
@[stacks 00UV "Kähler fiber criterion for an unramified point"]
theorem iff_subsingleton_kaehlerFiber [Module.Finite S Ω[S⁄R]] (q : Ideal S) [q.IsPrime] :
    IsUnramifiedAt R q ↔ Subsingleton (q.Fiber Ω[S⁄R]) := by
  exact (iff_subsingleton_localizedKaehler q).trans
    (subsingleton_localizedModule_iff_fiber q)

/-!
The source clauses quantify a base point and a point above it. Keep that form
as the canonical owner; the `..._at` declarations below are convenience
specializations at `q.asIdeal.under R`. The spectrum-level `fiberPrime`
packages the lying-over equality without introducing a proof-indexed ideal
carrier.
-/

/-- Vanishing of the localized Kähler differential module of a residue-field
fiber at a point over `p` is equivalent to pointwise unramifiedness. -/
@[stacks 00UV "localized fiber Kähler criterion for an unramified point"]
theorem iff_subsingleton_fiberKaehlerLocalized
    (p : PrimeSpectrum R) (q : PrimeSpectrum S)
    (hq : PrimeSpectrum.comap (algebraMap R S) q = p)
    [Module.Finite S Ω[S⁄R]] :
    IsUnramifiedAt R q.asIdeal ↔
      Subsingleton (LocalizedModule.AtPrime
        (PrimeSpectrum.fiberPrime p q hq).asIdeal
        Ω[p.asIdeal.Fiber S⁄p.asIdeal.ResidueField]) := by
  subst p
  letI : Module.Finite ((q.asIdeal.under R).Fiber S)
      Ω[(q.asIdeal.under R).Fiber S⁄(q.asIdeal.under R).ResidueField] :=
    Module.Finite.equiv
      (PrimeSpectrum.Fiber.kaehlerBase (R := R) (S := S) (q.asIdeal.under R)).symm
  exact (iff_subsingleton_kaehlerFiber q.asIdeal).trans
    ((subsingleton_localizedModule_iff_fiber (fiberPrimeAt R S q).asIdeal).trans
      (PrimeSpectrum.Fiber.kaehlerResidue (R := R) q).subsingleton_congr).symm

/-- Convenience specialization of the localized fiber criterion at the
contraction of a target point. -/
@[stacks 00UV "localized fiber Kähler criterion at a target point"]
theorem iff_subsingleton_fiberKaehlerLocalized_at
    (q : PrimeSpectrum S)
    [Module.Finite S Ω[S⁄R]] :
    IsUnramifiedAt R q.asIdeal ↔
      Subsingleton (LocalizedModule.AtPrime (fiberPrimeAt R S q).asIdeal
        Ω[(q.asIdeal.under R).Fiber S⁄(q.asIdeal.under R).ResidueField]) := by
  exact iff_subsingleton_fiberKaehlerLocalized
    (PrimeSpectrum.comap (algebraMap R S) q) q rfl

/- The same split is used for the residue-field fiber criterion. -/

/-- Vanishing of the Kähler differential residue fiber at a point over `p` is
equivalent to pointwise unramifiedness. -/
@[stacks 00UV "fiber Kähler criterion for an unramified point"]
theorem iff_subsingleton_fiberKaehlerFiber
    (p : PrimeSpectrum R) (q : PrimeSpectrum S)
    (hq : PrimeSpectrum.comap (algebraMap R S) q = p)
    [Module.Finite S Ω[S⁄R]] :
    IsUnramifiedAt R q.asIdeal ↔
      Subsingleton ((PrimeSpectrum.fiberPrime p q hq).asIdeal.Fiber
        Ω[p.asIdeal.Fiber S⁄p.asIdeal.ResidueField]) := by
  subst p
  exact (iff_subsingleton_kaehlerFiber q.asIdeal).trans
    (PrimeSpectrum.Fiber.kaehlerResidue (R := R) q).subsingleton_congr.symm

/-- Convenience specialization of the residue-fiber criterion at a target
point. -/
@[stacks 00UV "fiber Kähler criterion at a target point"]
theorem iff_subsingleton_fiberKaehlerFiber_at
    (q : PrimeSpectrum S)
    [Module.Finite S Ω[S⁄R]] :
    IsUnramifiedAt R q.asIdeal ↔
      Subsingleton ((fiberPrimeAt R S q).asIdeal.Fiber
        Ω[(q.asIdeal.under R).Fiber S⁄(q.asIdeal.under R).ResidueField]) := by
  exact iff_subsingleton_fiberKaehlerFiber
    (PrimeSpectrum.comap (algebraMap R S) q) q rfl

end IsUnramifiedAt

namespace UnramifiedAt

/-- The source-facing basic-open predicate follows from localized Kähler
vanishing at a finite-type target prime. -/
@[stacks 00UV "source-facing localized Kähler criterion"]
theorem of_subsingleton_localizedKaehler [FiniteType R S] (q : PrimeSpectrum S)
    (hOmega : Subsingleton (LocalizedModule.AtPrime q.asIdeal Ω[S⁄R])) :
    Algebra.UnramifiedAt R S q := by
  letI := (IsUnramifiedAt.iff_subsingleton_localizedKaehler q.asIdeal).mpr hOmega
  obtain ⟨g, hg, hgU⟩ := exists_unramified_of_isUnramifiedAt (R := R) q.asIdeal
  refine ⟨g, hg, ?_⟩
  rw [← IsScalarTower.algebraMap_eq R S (Localization.Away g)]
  change @Algebra.Unramified R _ (Localization.Away g) _
    (algebraMap R (Localization.Away g)).toAlgebra
  exact (toAlgebra_algebraMap (R := R) (S := Localization.Away g)).symm ▸ hgU

/-- The source-facing basic-open predicate follows from Kähler-fiber
vanishing at a finite-type target prime. -/
@[stacks 00UV "source-facing Kähler fiber criterion"]
theorem of_subsingleton_kaehlerFiber [FiniteType R S] (q : PrimeSpectrum S)
    (hOmega : Subsingleton (q.asIdeal.Fiber Ω[S⁄R])) :
    Algebra.UnramifiedAt R S q := by
  apply of_subsingleton_localizedKaehler q
  exact (IsUnramifiedAt.iff_subsingleton_localizedKaehler q.asIdeal).mp
    ((IsUnramifiedAt.iff_subsingleton_kaehlerFiber q.asIdeal).mpr hOmega)

/-- The source-facing predicate follows from vanishing of the localized
Kähler module of the residue-field fiber. -/
@[stacks 00UV "source-facing localized fiber Kähler criterion"]
theorem of_subsingleton_fiberKaehlerLocalized [FiniteType R S] (q : PrimeSpectrum S)
    (hOmega :
      Subsingleton (LocalizedModule.AtPrime (fiberPrimeAt R S q).asIdeal
        Ω[(q.asIdeal.under R).Fiber S⁄(q.asIdeal.under R).ResidueField])) :
    Algebra.UnramifiedAt R S q := by
  apply of_subsingleton_localizedKaehler q
  exact (IsUnramifiedAt.iff_subsingleton_localizedKaehler q.asIdeal).mp
    ((IsUnramifiedAt.iff_subsingleton_fiberKaehlerLocalized_at q).mpr hOmega)

/-- The source-facing predicate follows from vanishing of the Kähler
differential residue fiber at the canonical fiber prime. -/
@[stacks 00UV "source-facing fiber Kähler criterion"]
theorem of_subsingleton_fiberKaehlerFiber [FiniteType R S] (q : PrimeSpectrum S)
    (hOmega :
      Subsingleton ((fiberPrimeAt R S q).asIdeal.Fiber
        Ω[(q.asIdeal.under R).Fiber S⁄(q.asIdeal.under R).ResidueField])) :
    Algebra.UnramifiedAt R S q := by
  apply of_subsingleton_localizedKaehler q
  exact (IsUnramifiedAt.iff_subsingleton_localizedKaehler q.asIdeal).mp
    ((IsUnramifiedAt.iff_subsingleton_fiberKaehlerFiber_at q).mpr hOmega)

end UnramifiedAt

namespace GUnramifiedAt

/-- The source-facing G-unramified predicate follows from localized Kähler
vanishing at a finitely presented target prime. -/
@[stacks 00UV "source-facing localized Kähler criterion"]
theorem of_subsingleton_localizedKaehler [FinitePresentation R S] (q : PrimeSpectrum S)
    (hOmega : Subsingleton (LocalizedModule.AtPrime q.asIdeal Ω[S⁄R])) :
    Algebra.GUnramifiedAt R S q := by
  letI := (IsUnramifiedAt.iff_subsingleton_localizedKaehler q.asIdeal).mpr hOmega
  obtain ⟨g, hg, hgU⟩ := exists_unramified_of_isUnramifiedAt (R := R) q.asIdeal
  letI := hgU
  letI : FinitePresentation S (Localization.Away g) :=
    IsLocalization.Away.finitePresentation g
  letI : FinitePresentation R (Localization.Away g) :=
    FinitePresentation.trans R S (Localization.Away g)
  have hgG : GUnramified R (Localization.Away g) := {}
  refine ⟨g, hg, ?_⟩
  rw [← IsScalarTower.algebraMap_eq R S (Localization.Away g)]
  change @Algebra.GUnramified R (Localization.Away g) _ _
    (algebraMap R (Localization.Away g)).toAlgebra
  exact (toAlgebra_algebraMap (R := R) (S := Localization.Away g)).symm ▸ hgG

/-- The source-facing G-unramified predicate follows from Kähler-fiber
vanishing at a finitely presented target prime. -/
@[stacks 00UV "source-facing Kähler fiber criterion"]
theorem of_subsingleton_kaehlerFiber [FinitePresentation R S] (q : PrimeSpectrum S)
    (hOmega : Subsingleton (q.asIdeal.Fiber Ω[S⁄R])) :
    Algebra.GUnramifiedAt R S q := by
  apply of_subsingleton_localizedKaehler q
  exact (IsUnramifiedAt.iff_subsingleton_localizedKaehler q.asIdeal).mp
    ((IsUnramifiedAt.iff_subsingleton_kaehlerFiber q.asIdeal).mpr hOmega)

/-- The source-facing G-unramified predicate follows from vanishing of the
localized Kähler module of the residue-field fiber. -/
@[stacks 00UV "source-facing localized fiber Kähler criterion"]
theorem of_subsingleton_fiberKaehlerLocalized [FinitePresentation R S] (q : PrimeSpectrum S)
    (hOmega :
      Subsingleton (LocalizedModule.AtPrime (fiberPrimeAt R S q).asIdeal
        Ω[(q.asIdeal.under R).Fiber S⁄(q.asIdeal.under R).ResidueField])) :
    Algebra.GUnramifiedAt R S q := by
  apply of_subsingleton_localizedKaehler q
  exact (IsUnramifiedAt.iff_subsingleton_localizedKaehler q.asIdeal).mp
    ((IsUnramifiedAt.iff_subsingleton_fiberKaehlerLocalized_at q).mpr hOmega)

/-- The source-facing G-unramified predicate follows from vanishing of the
Kähler differential residue fiber at the canonical fiber prime. -/
@[stacks 00UV "source-facing fiber Kähler criterion"]
theorem of_subsingleton_fiberKaehlerFiber [FinitePresentation R S] (q : PrimeSpectrum S)
    (hOmega :
      Subsingleton ((fiberPrimeAt R S q).asIdeal.Fiber
        Ω[(q.asIdeal.under R).Fiber S⁄(q.asIdeal.under R).ResidueField])) :
    Algebra.GUnramifiedAt R S q := by
  apply of_subsingleton_localizedKaehler q
  exact (IsUnramifiedAt.iff_subsingleton_localizedKaehler q.asIdeal).mp
    ((IsUnramifiedAt.iff_subsingleton_fiberKaehlerFiber_at q).mpr hOmega)

end GUnramifiedAt

end Algebra
