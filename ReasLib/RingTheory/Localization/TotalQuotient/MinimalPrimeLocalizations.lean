module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.KrullDimension.Zero
public import ReasLib.RingTheory.Spectrum.Prime.Localization.Homeomorph

@[expose] public section

/-! # Total fractions and modules at the minimal primes

The ring and module comparisons use local rings, including for nonreduced rings.
No finiteness assumption is imposed on the module.
-/

universe u v w

noncomputable section

namespace Localization.MinimalPrimeLocalizations

variable (R : Type u) [CommRing R]

local instance (p : minimalPrimes R) : p.1.IsPrime := p.2.isPrime

variable [Finite (minimalPrimes R)]

local instance : Fintype (minimalPrimes R) := Fintype.ofFinite _

/-- Separating numerators, with a regular common denominator for any coordinate denominators. -/
theorem exists_separators
    (hzdiv : (⋃ p : minimalPrimes R, (p.1 : Set R)) =
      {x : R | x ∉ nonZeroDivisors R}) :
    ∃ t : minimalPrimes R → R,
      (∀ p, t p ∉ p.1) ∧
      (∀ p q, p ≠ q → algebraMap R (Localization.AtPrime q.1) (t p) = 0) ∧
      (∀ (a : minimalPrimes R → R), (∀ p, a p ∉ p.1) →
        (∑ p, t p * a p) ∈ nonZeroDivisors R) := by
  classical
  letI := Fintype.ofFinite (minimalPrimes R)
  have hsep (p : minimalPrimes R) (q : {q : minimalPrimes R // q ≠ p}) :
      ∃ c : R, algebraMap R (Localization.AtPrime q.1.1) c = 0 ∧ c ∉ p.1 := by
    have hnle : ¬ q.1.1 ≤ p.1 := by
      intro h
      exact q.2 (Subtype.ext (h.antisymm (p.2.2 q.1.2.1 h)))
    obtain ⟨x, hxq, hxp⟩ := SetLike.not_le_iff_exists.mp hnle
    letI : Ring.KrullDimLE 0 (Localization.AtPrime q.1.1) :=
      Ring.KrullDimLE.of_isLocalization q.1.1 q.1.2 _
    have hnil : IsNilpotent (algebraMap R (Localization.AtPrime q.1.1) x) :=
      Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ q.1.1 x).mpr hxq)
    obtain ⟨n, hn⟩ := hnil
    refine ⟨x ^ n, ?_, ?_⟩
    · simpa only [map_pow] using hn
    · exact fun h ↦ hxp (p.2.isPrime.mem_of_pow_mem n h)
  choose c hc_zero hc_not using hsep
  let t (p : minimalPrimes R) : R := ∏ q : {q : minimalPrimes R // q ≠ p}, c p q
  have ht_not (p : minimalPrimes R) : t p ∉ p.1 := by
    dsimp only [t]
    intro h
    rw [p.2.isPrime.prod_mem_iff] at h
    obtain ⟨q, _, hq⟩ := h
    exact hc_not p q hq
  have ht_zero (p q : minimalPrimes R) (hpq : p ≠ q) :
      algebraMap R (Localization.AtPrime q.1) (t p) = 0 := by
    dsimp only [t]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨q, hpq.symm⟩) (hc_zero p ⟨q, hpq.symm⟩)
  have hsum_map (a : minimalPrimes R → R) (p : minimalPrimes R) :
      algebraMap R (Localization.AtPrime p.1) (∑ q, t q * a q) =
        algebraMap R (Localization.AtPrime p.1) (t p * a p) := by
    rw [map_sum, Finset.sum_eq_single p]
    · intro q _ hqp
      rw [map_mul, ht_zero q p hqp, zero_mul]
    · simp
  have hsum_regular (a : minimalPrimes R → R) (ha : ∀ p, a p ∉ p.1) :
      (∑ p, t p * a p) ∈ nonZeroDivisors R := by
    have hnot (p : minimalPrimes R) : (∑ q, t q * a q) ∉ p.1 := by
      apply (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.1) p.1 _).mp
      rw [hsum_map, map_mul]
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ p.1 _).mpr (ht_not p)).mul
        ((IsLocalization.AtPrime.isUnit_to_map_iff _ p.1 _).mpr (ha p))
    by_contra h
    have hmem : (∑ p, t p * a p) ∈ ⋃ p : minimalPrimes R, (p.1 : Set R) := by
      rw [hzdiv]
      exact h
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
    exact hnot p hp
  exact ⟨t, ht_not, ht_zero, hsum_regular⟩

/-- The product has the localization universal property: separating elements let us combine
the coordinate fractions and the coordinate equality witnesses into a common regular denominator. -/
theorem fractionRing_isLocalization_pi_minimalPrimeLocalizations
    (hzdiv :
      (⋃ p : minimalPrimes R, (p.1 : Set R)) =
        {x : R | x ∉ nonZeroDivisors R}) :
    IsLocalization (nonZeroDivisors R)
      (∀ p : minimalPrimes R, Localization.AtPrime p.1) := by
  classical
  obtain ⟨t, ht_not, ht_zero, hsum_regular⟩ := exists_separators R hzdiv
  have hsum_map (a : minimalPrimes R → R) (p : minimalPrimes R) :
      algebraMap R (Localization.AtPrime p.1) (∑ q, t q * a q) =
        algebraMap R (Localization.AtPrime p.1) (t p * a p) := by
    rw [map_sum, Finset.sum_eq_single p]
    · intro q _ hqp
      rw [map_mul, ht_zero q p hqp, zero_mul]
    · simp
  refine
    { map_units := ?_
      surj := ?_
      exists_of_eq := ?_ }
  · intro s
    apply Pi.isUnit_iff.mpr
    intro p
    change IsUnit (algebraMap R (Localization.AtPrime p.1) (s : R))
    apply (IsLocalization.AtPrime.isUnit_to_map_iff _ p.1 (s : R)).mpr
    exact fun hp ↦ Set.disjoint_left.mp
      (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes p.2) hp s.2
  · intro z
    choose a ha using fun p : minimalPrimes R ↦ IsLocalization.surj p.1.primeCompl (z p)
    refine ⟨(∑ p, t p * (a p).1,
      ⟨∑ p, t p * ((a p).2 : R), hsum_regular _ (fun p ↦ (a p).2.2)⟩), ?_⟩
    funext p
    change z p * algebraMap R (Localization.AtPrime p.1) (∑ q, t q * ((a q).2 : R)) =
      algebraMap R (Localization.AtPrime p.1) (∑ q, t q * (a q).1)
    rw [hsum_map, hsum_map, map_mul, map_mul, ← mul_assoc,
      mul_comm (z p), mul_assoc, ha p]
  · intro x y hxy
    have hcoord (p : minimalPrimes R) :
        algebraMap R (Localization.AtPrime p.1) x =
          algebraMap R (Localization.AtPrime p.1) y := congr_fun hxy p
    choose a ha using fun p : minimalPrimes R ↦
      IsLocalization.exists_of_eq (M := p.1.primeCompl) (hcoord p)
    refine ⟨⟨∑ p, t p * (a p : R), hsum_regular _ (fun p ↦ (a p).2)⟩, ?_⟩
    change (∑ p, t p * (a p : R)) * x = (∑ p, t p * (a p : R)) * y
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    simpa only [mul_assoc] using congrArg (fun r : R ↦ t p * r) (ha p)

/-- Canonical total-ring decomposition. -/
def fractionRingEquiv
    (hzdiv : (⋃ p : minimalPrimes R, (p.1 : Set R)) =
      {x : R | x ∉ nonZeroDivisors R}) :
    FractionRing R ≃ₐ[R] ∀ p : minimalPrimes R, Localization.AtPrime p.1 := by
  letI := fractionRing_isLocalization_pi_minimalPrimeLocalizations R hzdiv
  exact IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) _

omit [Finite (minimalPrimes R)] in
/-- A regular denominator avoids every minimal prime. -/
theorem regular_le_primeCompl (p : minimalPrimes R) :
    nonZeroDivisors R ≤ p.1.primeCompl := by
  intro s hs hp
  exact Set.disjoint_left.mp
    (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes p.2) hp hs

variable (M : Type v) [AddCommGroup M] [Module R M]

/-- Coordinatewise canonical localization of total fractions of an arbitrary module. -/
def moduleToPi : LocalizedModule (nonZeroDivisors R) M →ₗ[R]
    ∀ p : minimalPrimes R, LocalizedModule p.1.primeCompl M :=
  LinearMap.pi fun p ↦ LocalizedModule.liftOfLE
    (nonZeroDivisors R) p.1.primeCompl (regular_le_primeCompl R p)

omit [Finite (minimalPrimes R)] in
/-- The map preserves the numerator and denominator in each coordinate. -/
@[simp] theorem moduleToPi_mk (m : M) (s : nonZeroDivisors R) (p : minimalPrimes R) :
    moduleToPi R M (LocalizedModule.mk m s) p =
      LocalizedModule.mk m ⟨s.1, regular_le_primeCompl R p s.2⟩ := by
  simpa only [moduleToPi, LinearMap.pi_apply, ← IsLocalizedModule.mk_eq_mk'] using
    (IsLocalizedModule.liftOfLE_mk' (nonZeroDivisors R) p.1.primeCompl
      (regular_le_primeCompl R p) (LocalizedModule.mkLinearMap (nonZeroDivisors R) M)
      (LocalizedModule.mkLinearMap p.1.primeCompl M) m s)

omit [Finite (minimalPrimes R)] in
/-- A scalar vanishing in a local ring kills its localized module. -/
theorem smul_eq_zero_of_localization_eq_zero (p : minimalPrimes R) (r : R)
    (hr : algebraMap R (Localization.AtPrime p.1) r = 0)
    (z : LocalizedModule p.1.primeCompl M) : r • z = 0 := by
  have hr' : algebraMap R (Localization.AtPrime p.1) r =
      algebraMap R (Localization.AtPrime p.1) 0 := by simpa using hr
  have h := IsLocalization.exists_of_eq (M := p.1.primeCompl) hr'
  obtain ⟨a, ha⟩ := h
  have har : (a : R) * r = 0 := by simpa using ha
  apply (IsLocalizedModule.smul_inj (LocalizedModule.mkLinearMap p.1.primeCompl M) a _ _).mp
  simp only [smul_zero, Submonoid.smul_def, ← mul_smul, har, zero_smul]

/-- The coordinate map is bijective under exactly the total-ring hypotheses. -/
theorem moduleToPi_bijective
    (hzdiv : (⋃ p : minimalPrimes R, (p.1 : Set R)) =
      {x : R | x ∉ nonZeroDivisors R}) : Function.Bijective (moduleToPi R M) := by
  classical
  obtain ⟨t, ht_not, ht_zero, hregular⟩ := exists_separators R hzdiv
  have hsum (a : minimalPrimes R → R) (p : minimalPrimes R) :
      algebraMap R (Localization.AtPrime p.1) (∑ q, t q * a q) =
        algebraMap R (Localization.AtPrime p.1) (t p * a p) := by
    rw [map_sum, Finset.sum_eq_single p]
    · intro q _ hqp
      rw [map_mul, ht_zero q p hqp, zero_mul]
    · simp
  constructor
  · suffices hzero : ∀ z, moduleToPi R M z = 0 → z = 0 by
      intro x y hxy
      apply sub_eq_zero.mp
      apply hzero
      simp only [map_sub, hxy, sub_self]
    intro z hz
    induction z using LocalizedModule.induction_on with | _ m s =>
    have hm (p : minimalPrimes R) :
        LocalizedModule.mk m (⟨s.1, regular_le_primeCompl R p s.2⟩ : p.1.primeCompl) = 0 := by
      simpa using congr_fun hz p
    have hex (p : minimalPrimes R) : ∃ a : p.1.primeCompl, a • m = 0 := by
      exact (IsLocalizedModule.mk'_eq_zero' (LocalizedModule.mkLinearMap p.1.primeCompl M) _).mp
        (by simpa only [← IsLocalizedModule.mk_eq_mk'] using hm p)
    choose a ha using hex
    let b : nonZeroDivisors R := ⟨∑ p, t p * (a p : R), hregular _ (fun p ↦ (a p).2)⟩
    rw [IsLocalizedModule.mk_eq_mk']
    apply (IsLocalizedModule.mk'_eq_zero' (LocalizedModule.mkLinearMap (nonZeroDivisors R) M) s).mpr
    refine ⟨b, ?_⟩
    change (∑ p, t p * (a p : R)) • m = 0
    simp only [Finset.sum_smul, mul_smul, ← Submonoid.smul_def (a _), ha, smul_zero,
      Finset.sum_const_zero]
  · intro z
    have hex (p : minimalPrimes R) : ∃ a : M × p.1.primeCompl,
        LocalizedModule.mk a.1 a.2 = z p := by
      exact (z p).induction_on fun m s ↦ ⟨(m, s), rfl⟩
    choose a ha using hex
    let b : nonZeroDivisors R := ⟨∑ p, t p * ((a p).2 : R),
      hregular _ (fun p ↦ (a p).2.2)⟩
    refine ⟨LocalizedModule.mk (∑ p, t p • (a p).1) b, ?_⟩
    funext p
    rw [moduleToPi_mk]
    rw [IsLocalizedModule.mk_eq_mk']
    apply (IsLocalizedModule.mk'_eq_iff (S := p.1.primeCompl)
      (f := LocalizedModule.mkLinearMap p.1.primeCompl M)).mpr
    change LocalizedModule.mkLinearMap p.1.primeCompl M (∑ q, t q • (a q).1) =
      (b : R) • z p
    rw [map_sum, Finset.sum_eq_single p]
    · rw [map_smul, ← ha p]
      have hb : algebraMap R (Localization.AtPrime p.1) (b : R) =
          algebraMap R (Localization.AtPrime p.1) (t p * ((a p).2 : R)) := hsum _ p
      have hd := smul_eq_zero_of_localization_eq_zero R M p
        ((b : R) - t p * ((a p).2 : R)) (by simpa using sub_eq_zero.mpr hb)
        (LocalizedModule.mk (a p).1 (a p).2)
      have he : (b : R) • LocalizedModule.mk (a p).1 (a p).2 =
          (t p * ((a p).2 : R)) • LocalizedModule.mk (a p).1 (a p).2 :=
        sub_eq_zero.mp (by simpa only [sub_smul] using hd)
      have hc : ((a p).2 : R) • LocalizedModule.mk (a p).1 (a p).2 =
          LocalizedModule.mkLinearMap p.1.primeCompl M (a p).1 := by
        simpa only [← IsLocalizedModule.mk_eq_mk', Submonoid.smul_def] using
          (IsLocalizedModule.mk'_cancel' (LocalizedModule.mkLinearMap p.1.primeCompl M)
            (a p).1 (a p).2)
      rw [he, mul_smul, hc]
    · intro q _ hqp
      rw [map_smul]
      exact smul_eq_zero_of_localization_eq_zero R M p (t q) (ht_zero q p hqp) _
    · simp

omit [Finite (minimalPrimes R)] in
/-- The comparison is natural for arbitrary linear maps. -/
theorem moduleToPi_natural {N : Type w} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (z : LocalizedModule (nonZeroDivisors R) M)
    (p : minimalPrimes R) :
    moduleToPi R N
        (IsLocalizedModule.map (nonZeroDivisors R) (LocalizedModule.mkLinearMap _ M)
          (LocalizedModule.mkLinearMap _ N) f z) p =
      IsLocalizedModule.map p.1.primeCompl (LocalizedModule.mkLinearMap _ M)
        (LocalizedModule.mkLinearMap _ N) f (moduleToPi R M z p) := by
  induction z using LocalizedModule.induction_on with | _ m s =>
  simp only [IsLocalizedModule.map_LocalizedModules, moduleToPi_mk]

end Localization.MinimalPrimeLocalizations
