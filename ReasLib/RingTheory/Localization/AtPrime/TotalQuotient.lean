module

public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.BaseChange
public import ReasLib.RingTheory.Localization.TotalQuotient.Algebra
public import Mathlib.RingTheory.Flat.Localization

@[expose] public section

/-!
# Total Quotient Rings at a Prime

This module relates the total quotient ring of a commutative ring to a further
localization of a prime localization.
-/

universe u v

open scoped nonZeroDivisors

namespace Localization.AtPrime

variable {R : Type u} [CommRing R]

/-- The total quotient ring of `R`, localized at the complement of a prime,
is a localization of the local ring at that prime by the images of the
nonzerodivisors of `R`. -/
theorem totalFraction_isLocalization (P : Ideal R) [P.IsPrime] :
    IsLocalization (Algebra.algebraMapSubmonoid (Localization.AtPrime P) (nonZeroDivisors R))
      (Localization (Algebra.algebraMapSubmonoid (FractionRing R) P.primeCompl)) := by
  exact IsLocalization.isLocalization_of_algEquiv
    (Algebra.algebraMapSubmonoid (Localization.AtPrime P) (nonZeroDivisors R))
    (Localization.tensorRightAlgEquiv P.primeCompl (FractionRing R))

end Localization.AtPrime

namespace Localization

variable {R : Type u} [CommRing R]

/-- Localizing the total quotient ring of a reduced ring with finitely many minimal primes
at `M` gives a total quotient ring of any localization of `R` at `M`. -/
theorem totalFraction_isFractionRing_of_isLocalization [IsReduced R]
    (M : Submonoid R) (S : Type v) [CommRing S] [Algebra R S] [IsLocalization M S]
    [Algebra S (Localization (Algebra.algebraMapSubmonoid (FractionRing R) M))]
    [IsScalarTower R S (Localization (Algebra.algebraMapSubmonoid (FractionRing R) M))]
    (hfinite : (minimalPrimes R).Finite) :
    IsFractionRing S (Localization (Algebra.algebraMapSubmonoid (FractionRing R) M)) := by
  let Q := FractionRing R
  let L := Localization (Algebra.algebraMapSubmonoid Q M)
  let D := Algebra.algebraMapSubmonoid S (nonZeroDivisors R)
  letI : IsLocalization D L :=
    IsLocalization.commutes S Q L M (nonZeroDivisors R)
  have hfactorQ (a : Q) : ∃ b : Q, a = a ^ 2 * b := by
    let f := totalQuotientToFractionRingPi R
    have hf := totalQuotientToFractionRingPi_bijective R hfinite
    obtain ⟨b, hb⟩ := hf.surjective (fun q ↦ (f a q)⁻¹)
    refine ⟨b, hf.injective ?_⟩
    ext q
    change f a q = (f (a ^ 2 * b)) q
    rw [map_mul, map_pow]
    change f a q = (f a q) ^ 2 * f b q
    rw [congrFun hb q]
    by_cases h : f a q = 0
    · simp [h]
    · simp [pow_two, h]
  have hfactorL (a : L) : ∃ b : L, a = a ^ 2 * b := by
    obtain ⟨⟨q, d⟩, hd⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid Q M) a
    obtain ⟨b, hb⟩ := hfactorQ q
    refine ⟨algebraMap Q L b * algebraMap Q L d, ?_⟩
    apply (IsLocalization.map_units L d).mul_right_cancel
    calc
      a * algebraMap Q L d = algebraMap Q L q := hd
      _ = (algebraMap Q L q) ^ 2 * algebraMap Q L b := by
        conv_lhs => rw [hb]
        rw [map_mul, map_pow]
      _ = (a ^ 2 * (algebraMap Q L b * algebraMap Q L d)) * algebraMap Q L d := by
        rw [← hd]
        ring
  apply IsLocalization.of_le D (nonZeroDivisors S)
    (IsLocalization.map_nonZeroDivisors_le M S)
  intro r hr
  let a := algebraMap S L r
  have ha : a ∈ nonZeroDivisors L := IsLocalization.nonZeroDivisors_le_comap D L hr
  obtain ⟨b, hb⟩ := hfactorL a
  have hz : a * (1 - a * b) = 0 := by
    calc
      a * (1 - a * b) = a - a ^ 2 * b := by ring
      _ = 0 := sub_eq_zero.mpr hb
  have hab : a * b = 1 := (sub_eq_zero.mp
    ((mem_nonZeroDivisors_iff_left.mp ha) _ hz)).symm
  exact isUnit_iff_exists_inv.mpr ⟨b, hab⟩

/-- The canonical map on total quotient rings is a localization when the source is reduced
with finitely many minimal primes and the target is any localization of the source. -/
theorem totalQuotient_isLocalization [IsReduced R]
    (M : Submonoid R) (S : Type v) [CommRing S] [Algebra R S] [IsLocalization M S]
    [Module.Flat R S] (hfinite : (minimalPrimes R).Finite) :
    letI : Algebra (FractionRing R) (FractionRing S) :=
      (totalQuotientAlgMap (R := R) (S := S)).toRingHom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (FractionRing R) M) (FractionRing S) := by
  let Q := FractionRing R
  let L := Localization (Algebra.algebraMapSubmonoid Q M)
  letI : Algebra S L := localizationAlgebra M Q
  letI : IsScalarTower R S L := isScalarTower_localizationAlgebra M Q
  letI : IsFractionRing S L := totalFraction_isFractionRing_of_isLocalization M S hfinite
  let e : L ≃ₐ[S] FractionRing S := IsLocalization.algEquiv (nonZeroDivisors S) L _
  letI : Algebra Q (FractionRing S) :=
    (totalQuotientAlgMap (R := R) (S := S)).toRingHom.toAlgebra
  have h : e.toRingHom.comp (algebraMap Q L) = algebraMap Q (FractionRing S) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext r
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply R Q L,
      IsScalarTower.algebraMap_apply R S L]
    change e (algebraMap S L (algebraMap R S r)) = _
    rw [e.commutes]
    exact (totalQuotientAlgMap_apply (R := R) (S := S) r).symm
  exact IsLocalization.isLocalization_of_algEquiv
    (Algebra.algebraMapSubmonoid Q M)
    ({ e.toRingEquiv with commutes' := DFunLike.congr_fun h } : L ≃ₐ[Q] FractionRing S)

end Localization

namespace Localization.AtPrime

variable {R : Type u} [CommRing R]

/-- For a reduced ring with finitely many minimal primes, further localizing its total
quotient ring at a prime gives the total quotient ring of the prime localization. -/
theorem totalFraction_isFractionRing [IsReduced R] (P : Ideal R) [P.IsPrime]
    (hfinite : (minimalPrimes R).Finite) :
    IsFractionRing (Localization.AtPrime P)
      (Localization (Algebra.algebraMapSubmonoid (FractionRing R) P.primeCompl)) :=
  totalFraction_isFractionRing_of_isLocalization P.primeCompl (Localization.AtPrime P) hfinite

end Localization.AtPrime
