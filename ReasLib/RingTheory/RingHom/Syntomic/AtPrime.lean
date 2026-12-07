module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.RingHom
public import ReasLib.RingTheory.RingHom.Fiber.Local.CompleteIntersection
public import ReasLib.RingTheory.RingHom.Local.AtPrime
public import ReasLib.RingTheory.RingHom.Syntomic.Basic
public import ReasLib.RingTheory.CompleteIntersection.OverField.Locality
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Syntomic
public import ReasLib.RingTheory.RingHom.Fiber.Localization.CompleteIntersection

@[expose] public section

/-!
# Syntomic Ring Homomorphisms at a Prime

The elementary pointwise predicates in this leaf are phrased for an arbitrary
ring homomorphism, so users do not need to install an ambient `Algebra`
instance merely to formulate a local criterion.

@stack 00SY
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A ring homomorphism is syntomic at `q` when it is syntomic on a
principal-open neighbourhood of `q`. -/
@[stacks 00SY "syntomic at a prime"]
def SyntomicAtPrime (f : R →+* S) (q : PrimeSpectrum S) : Prop :=
  AtPrime (fun g ↦ g.Syntomic) f q

namespace SyntomicAtPrime

/-- Syntomicity at a target prime is the existence of a syntomic restriction
to a principal-open neighborhood. -/
theorem iff_exists_away (f : R →+* S) (q : PrimeSpectrum S) :
    f.SyntomicAtPrime q ↔
      ∃ g : S, g ∉ q.asIdeal ∧
        ((algebraMap S (Localization.Away g)).comp f).Syntomic := Iff.rfl

/-- The local finite-presentation, flatness, and complete-intersection-fiber
criterion for syntomicity at a target prime. -/
@[stacks 00SY "local criterion for syntomicity at a prime"]
def LocalCriterion (f : R →+* S) (q : PrimeSpectrum S) : Prop :=
  f.FinitePresentationAt q ∧ f.FlatAt q ∧
    RingHom.Fiber.IsCompleteIntersectionAt f q

end SyntomicAtPrime

namespace Syntomic

/-- A syntomic ring homomorphism is syntomic at every target prime. -/
theorem atPrime {f : R →+* S} (hf : f.Syntomic) (q : PrimeSpectrum S) :
    f.SyntomicAtPrime q := sorry

end Syntomic

namespace HasLocalCompleteIntersectionFibers

/-- Local complete-intersection fibers give the complete-intersection property
of the canonical local fiber at every target prime. -/
@[stacks 00SY "complete-intersection fiber at a prime"]
theorem isCompleteIntersectionAt {f : R →+* S}
    (hf : f.HasLocalCompleteIntersectionFibers) (q : PrimeSpectrum S) :
    RingHom.Fiber.IsCompleteIntersectionAt f q := by
  letI := f.toAlgebra
  letI : IsLocalCompleteIntersection (q.asIdeal.under R).ResidueField
      ((q.asIdeal.under R).Fiber S) := hf (PrimeSpectrum.comap f q)
  have h := (IsLocalCompleteIntersection.iff_forall_prime
    (k := (q.asIdeal.under R).ResidueField)).mp inferInstance (fiberPrimeAt R S q)
  unfold Fiber.IsCompleteIntersectionAt
  rw [Algebra.Fiber.localRingAtResidueFieldAlgebra_eq]
  exact h

end HasLocalCompleteIntersectionFibers

namespace SyntomicAtPrime

/-- The relative-global-complete-intersection neighbourhood criterion is
equivalent to syntomicity at a target prime. -/
@[stacks 00SY "syntomic and relative global complete intersection at a prime"]
theorem iff_relativeGlobalCompleteIntersection {f : R →+* S} (q : PrimeSpectrum S) :
    f.SyntomicAtPrime q ↔ IsRelativeGlobalCompleteIntersection.AtPrime f q := sorry

/-- The finite-presentation, local-flatness, and local-fiber-complete-
intersection criterion is equivalent to syntomicity at a target prime. -/
@[stacks 00SY "local criterion for syntomicity at a prime"]
theorem iff_localCriterion {f : R →+* S} (q : PrimeSpectrum S) :
    f.SyntomicAtPrime q ↔ SyntomicAtPrime.LocalCriterion f q := sorry

/-- Syntomicity at a target prime supplies finite presentation on a principal-
open neighbourhood. -/
theorem finitePresentationAt {f : R →+* S} {q : PrimeSpectrum S}
    (hf : f.SyntomicAtPrime q) : f.FinitePresentationAt q := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, hg, hfg.2.1⟩

/-- Syntomicity at a target prime supplies flatness of the induced local ring
homomorphism. -/
theorem flatAt {f : R →+* S} {q : PrimeSpectrum S}
    (hf : f.SyntomicAtPrime q) : f.FlatAt q := by
  letI := f.toAlgebra
  obtain ⟨g, hg, hfg⟩ := hf
  have hle : Submonoid.powers g ≤ q.asIdeal.primeCompl :=
    Submonoid.powers_le.mpr hg
  letI := IsLocalization.localizationAlgebraOfSubmonoidLe
    (Localization.Away g) (Localization.AtPrime q.asIdeal)
    (Submonoid.powers g) q.asIdeal.primeCompl hle
  letI := IsLocalization.localization_isScalarTower_of_submonoid_le
    (Localization.Away g) (Localization.AtPrime q.asIdeal)
    (Submonoid.powers g) q.asIdeal.primeCompl hle
  letI : IsScalarTower R (Localization.Away g) (Localization.AtPrime q.asIdeal) :=
    IsScalarTower.to₁₃₄ R S (Localization.Away g) (Localization.AtPrime q.asIdeal)
  letI := IsLocalization.isLocalization_of_submonoid_le
    (Localization.Away g) (Localization.AtPrime q.asIdeal)
    (Submonoid.powers g) q.asIdeal.primeCompl hle
  have hflat := hfg.1
  have hcomp : (algebraMap S (Localization.Away g)).comp f =
      algebraMap R (Localization.Away g) := rfl
  rw [hcomp] at hflat
  haveI : Module.Flat R (Localization.Away g) := RingHom.flat_algebraMap_iff.mp hflat
  haveI : Module.Flat (Localization.Away g) (Localization.AtPrime q.asIdeal) :=
    IsLocalization.flat _ (q.asIdeal.primeCompl.map (algebraMap S (Localization.Away g)))
  haveI : Module.Flat R (Localization.AtPrime q.asIdeal) :=
    Module.Flat.trans R (Localization.Away g) (Localization.AtPrime q.asIdeal)
  letI : Algebra (Localization.AtPrime (Ideal.comap f q.asIdeal))
      (Localization.AtPrime q.asIdeal) := (f.localRingHomAt q).toAlgebra
  letI : IsScalarTower R (Localization.AtPrime (Ideal.comap f q.asIdeal))
      (Localization.AtPrime q.asIdeal) :=
    .of_algebraMap_eq fun x => (Localization.localRingHom_to_map _ _ _ rfl x).symm
  change Module.Flat (Localization.AtPrime (Ideal.comap f q.asIdeal))
    (Localization.AtPrime q.asIdeal)
  exact (Module.flat_iff_of_isLocalization
    (Localization.AtPrime (Ideal.comap f q.asIdeal))
    (Ideal.comap f q.asIdeal).primeCompl (Localization.AtPrime q.asIdeal)).mpr inferInstance

/-- Syntomicity at a target prime supplies a complete-intersection canonical
local fiber. -/
@[stacks 00SY "syntomicity gives a complete-intersection fiber at a prime"]
theorem isCompleteIntersectionAt {f : R →+* S} {q : PrimeSpectrum S}
    (hf : f.SyntomicAtPrime q) : RingHom.Fiber.IsCompleteIntersectionAt f q := by
  letI := f.toAlgebra
  obtain ⟨g, hg, hfg⟩ := hf
  have hcomp : (algebraMap S (Localization.Away g)).comp f =
      algebraMap R (Localization.Away g) := rfl
  rw [hcomp] at hfg
  have hF : IsLocalCompleteIntersection (q.asIdeal.under R).ResidueField
      ((q.asIdeal.under R).Fiber (Localization.Away g)) := by
    have h := hfg.2.2 (PrimeSpectrum.comap f q)
    unfold RingHom.Fiber.IsLocalCompleteIntersection RingHom.Fiber
      RingHom.Fiber.residueFieldAlgebra at h
    rw [toAlgebra_algebraMap] at h
    exact h
  have hAway := (Ideal.Fiber.isLocalCompleteIntersection_localizationAway_iff
    (q.asIdeal.under R) g).mp hF
  have hgF : (Algebra.TensorProduct.includeRight :
      S →ₐ[R] (q.asIdeal.under R).Fiber S) g ∉ (fiberPrimeAt R S q).asIdeal := by
    change g ∉ Ideal.comap (Algebra.TensorProduct.includeRight :
      S →ₐ[R] (q.asIdeal.under R).Fiber S).toRingHom (fiberPrimeAt R S q).asIdeal
    simpa only [PrimeSpectrum.fiberPrimeAt_comap_asIdeal] using hg
  have h := IsLocalCompleteIntersection.atPrime_of_localizationAway
    (fiberPrimeAt R S q) _ hgF hAway
  unfold Fiber.IsCompleteIntersectionAt
  rw [Algebra.Fiber.localRingAtResidueFieldAlgebra_eq]
  exact h

end SyntomicAtPrime

namespace IsRelativeGlobalCompleteIntersection.AtPrime

/-- A relative-global-complete-intersection neighbourhood is syntomic at the
same target prime. -/
theorem syntomicAt {f : R →+* S} {q : PrimeSpectrum S}
    (hf : IsRelativeGlobalCompleteIntersection.AtPrime f q) : f.SyntomicAtPrime q := by
  obtain ⟨g, hg, hfg⟩ := hf
  letI := ((algebraMap S (Localization.Away g)).comp f).toAlgebra
  exact ⟨g, hg, (show Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g)
    from hfg).syntomic⟩

end IsRelativeGlobalCompleteIntersection.AtPrime

namespace SyntomicAtPrime.LocalCriterion

/-- The local finite-presentation, flatness, and complete-intersection-fiber
criterion produces a relative-global-complete-intersection neighbourhood. -/
theorem relativeCIAt {f : R →+* S} {q : PrimeSpectrum S}
    (hf : SyntomicAtPrime.LocalCriterion f q) :
    IsRelativeGlobalCompleteIntersection.AtPrime f q := sorry

end SyntomicAtPrime.LocalCriterion

/-- At a target prime, syntomicity, the existence of a relative global complete
intersection neighbourhood, and the local finite-presentation, flatness, and
complete-intersection-fiber criterion are equivalent. -/
@[stacks 00SY "syntomicity at a prime"]
theorem SyntomicAtPrime.tfae (f : R →+* S) (q : PrimeSpectrum S) :
    List.TFAE
      [ f.SyntomicAtPrime q
      , IsRelativeGlobalCompleteIntersection.AtPrime f q
      , SyntomicAtPrime.LocalCriterion f q
      ] := sorry

end RingHom
