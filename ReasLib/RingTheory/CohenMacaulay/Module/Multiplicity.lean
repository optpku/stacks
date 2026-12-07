module

public import ReasLib.RingTheory.CohenMacaulay.Module.Quotient
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Scalar.Multiplicity
public import Mathlib.RingTheory.LocalRing.Length
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Filtration
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ENat.BigOperators

@[expose] public section

open scoped BigOperators Pointwise

universe u v

namespace Ring

/-- In a flat local extension, the order of an element after applying the algebra map is
the order downstairs multiplied by the length of the closed fibre.  This is the local
length comparison used by flat pullback of principal divisors. -/
theorem ord_algebraMap_of_flatLocal
    {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (x : A) :
    Ring.ord B (algebraMap A B x) =
      Ring.ord A x * Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map
        (algebraMap A B)) := by
  rw [Ring.ord, Ring.ord]
  have hspan : (Ideal.span ({x} : Set A)).map (algebraMap A B) =
      Ideal.span ({algebraMap A B x} : Set B) := by
    simp only [Ideal.map_span, Set.image_singleton]
  rw [← hspan]
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
    (Ideal.span ({x} : Set A))
  rw [e.toLinearEquiv.length_eq]
  exact IsLocalRing.length_baseChange A B (A ⧸ Ideal.span ({x} : Set A))

end Ring


namespace Module

/-- Principal quotients retain the representatives of the ambient quotient ring. -/
private def principalQuotientEquiv {R : Type u} [CommRing R] (I : Ideal R) (x : R) :
    QuotSMulTop x (R ⧸ I) ≃ₗ[R] R ⧸ (I ⊔ Ideal.span {x}) :=
  (Submodule.quotEquivOfEq _ _ (show
    x • (⊤ : Submodule R (R ⧸ I)) = Submodule.map I.mkQ (Ideal.span {x}) from by
      rw [Ideal.Quotient.smul_top, ← Ideal.submodule_span_eq, Submodule.map_span,
        Set.image_singleton]
      rfl)).trans (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span {x}))

private theorem ord_quotient_eq_length_sup {R : Type u} [CommRing R]
    (I : Ideal R) (x : R) :
    Ring.ord (R ⧸ I) (Ideal.Quotient.mk I x) =
      Module.length R (R ⧸ (I ⊔ Ideal.span {x})) := by
  have hspan : (Ideal.span {x}).map (Ideal.Quotient.mk I) =
      Ideal.span {Ideal.Quotient.mk I x} := by
    simp only [Ideal.map_span, Set.image_singleton]
  let Q := (R ⧸ I) ⧸ (Ideal.span {x}).map (Ideal.Quotient.mk I)
  let e : Q ≃ₐ[R] R ⧸ (I ⊔ Ideal.span {x}) :=
    { DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {x}) with commutes' := fun _ => rfl }
  change Module.length (R ⧸ I) ((R ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I x}) = _
  rw [← hspan]
  calc
    Module.length (R ⧸ I) Q = Module.length R Q :=
      (Module.length_eq_of_surjective (S := R) (R := R ⧸ I) (M := Q)
        Ideal.Quotient.mk_surjective).symm
    _ = Module.length R (R ⧸ (I ⊔ Ideal.span {x})) := e.toLinearEquiv.length_eq

/-- A finite module of support dimension at most zero has finite length. -/
private theorem finiteLength_of_supportDim_le_zero
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : Module.supportDim R N ≤ 0) : IsFiniteLength R N := by
  let h := Module.isTorsionBySet_annihilator R N
  letI := h.module
  haveI : Ring.KrullDimLE 0 (R ⧸ Module.annihilator R N) := by
    apply Ring.krullDimLE_iff.mpr
    simpa [← Module.supportDim_eq_ringKrullDim_quotient_annihilator] using hN
  haveI : IsArtinianRing (R ⧸ Module.annihilator R N) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  haveI : IsNoetherian (R ⧸ Module.annihilator R N) N :=
    (h.semilinearMap.isNoetherian_iff_of_bijective Function.bijective_id).mp inferInstance
  haveI : IsArtinian (R ⧸ Module.annihilator R N) N := inferInstance
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance,
      (h.semilinearMap.isArtinian_iff_of_bijective Function.bijective_id).mpr inferInstance⟩

/-- Finite length at a minimal support point, obtained from a proved prime filtration. -/
private theorem length_atMinimal_ne_top
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p : PrimeSpectrum R) (hp : Minimal (· ∈ Module.support R M) p) :
    Module.length (Localization.AtPrime p.asIdeal)
      (LocalizedModule.AtPrime p.asIdeal M) ≠ ⊤ := by
  obtain ⟨s, hs₀, hs₁⟩ := IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime R M
  have hp' := (Module.PrimeFiltration.minimal_primeFactor_iff_minimal_support s hs₀ hs₁ p).mpr hp
  rw [← Module.PrimeFiltration.multiplicity_eq_length s hs₀ hs₁ p hp']
  exact ENat.coe_ne_top _

/-- In dimension one, the minimal support points are exactly the nonclosed support points. -/
private theorem support_eq_insert_range_of_dim_one
    {R : Type u} [CommRing R] [IsLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    (hM : Module.supportDim R M = 1) {t : ℕ} (q : Fin t → PrimeSpectrum R)
    (hmin : ∀ i, Minimal (· ∈ Module.support R M) (q i))
    (hcomplete : ∀ p, Minimal (· ∈ Module.support R M) p → ∃ i, q i = p) :
    (∀ i, q i ≠ IsLocalRing.closedPoint R) ∧
      Module.support R M = Set.insert (IsLocalRing.closedPoint R) (Set.range q) := by
  haveI : Nontrivial M := (Module.supportDim_ne_bot_iff_nontrivial R M).mp (by
    rw [hM]
    exact WithBot.coe_ne_bot)
  have hc := IsLocalRing.closedPoint_mem_support R M
  have hne : ∀ i, q i ≠ IsLocalRing.closedPoint R := by
    intro i hi
    haveI : Subsingleton (Module.support R M) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.val = q i := le_antisymm (by rw [hi]; exact le_top)
        ((hmin i).le_of_le a.property (by rw [hi]; exact le_top))
      have hb : b.val = q i := le_antisymm (by rw [hi]; exact le_top)
        ((hmin i).le_of_le b.property (by rw [hi]; exact le_top))
      exact ha.trans hb.symm
    have hle := Order.krullDim_nonpos_of_subsingleton (α := Module.support R M)
    change Module.supportDim R M ≤ 0 at hle
    rw [hM] at hle
    exact (not_le_of_gt (show (0 : WithBot ℕ∞) < 1 by decide)) hle
  refine ⟨hne, Set.Subset.antisymm ?_ ?_⟩
  · intro p hp
    by_cases hpc : p = IsLocalRing.closedPoint R
    · exact Set.mem_insert_iff.mpr (Or.inl hpc)
    · have hd : Order.krullDim (Module.support R M) ≤ 1 := hM.le
      have hminimal : Minimal (· ∈ Module.support R M) p := by
        rcases Order.krullDim_le_one_iff.mp hd ⟨p, hp⟩ with hminp | hmaxp
        · exact ⟨hp, fun r hr hrp => hminp (show (⟨r, hr⟩ : Module.support R M) ≤ ⟨p, hp⟩ from hrp)⟩
        · exact (hpc (le_antisymm le_top
            (hmaxp (show (⟨p, hp⟩ : Module.support R M) ≤
              ⟨IsLocalRing.closedPoint R, hc⟩ from (show p ≤ IsLocalRing.closedPoint R from le_top))))).elim
      obtain ⟨i, hi⟩ := hcomplete p hminimal
      exact Set.mem_insert_of_mem _ ⟨i, hi⟩
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | ⟨i, rfl⟩
    · exact hc
    · exact (hmin i).prop

private theorem scalarMultiplicity_regular
    {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] (x : R) (hx : IsSMulRegular M x)
    (h₀ : IsFiniteLength R
      ((CategoryTheory.TwoPeriodicEndomorphism.ofZeroScalar M x).toCochainComplex.homology 0))
    (h₁ : IsFiniteLength R
      ((CategoryTheory.TwoPeriodicEndomorphism.ofZeroScalar M x).toCochainComplex.homology 1)) :
    (CategoryTheory.TwoPeriodicEndomorphism.ofZeroScalar M x).multiplicity h₀ h₁ =
      ((Module.length R (QuotSMulTop x M)).toNat : ℤ) := by
  let K := (CategoryTheory.TwoPeriodicEndomorphism.ofZeroScalar M x).toCochainComplex
  have hrange : (LinearMap.lsmul R M x).range = x • (⊤ : Submodule R M) := by
    ext m
    simp only [LinearMap.mem_range, LinearMap.lsmul_apply,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  let T₀ := K.sc' 1 0 1
  let e₀ := (CategoryTheory.Iso.toLinearEquiv
    (K.homologyIsoSc' 1 0 1
      ((ComplexShape.up (ZMod 2)).prev_eq' (by decide))
      ((ComplexShape.up (ZMod 2)).next_eq' (by decide)) ≪≫
        T₀.asIsoHomologyι (by rfl) ≪≫ T₀.moduleCatOpcyclesIso)).trans
          (Submodule.quotEquivOfEq _ _ hrange)
  let T₁ := K.sc' 0 1 0
  let e₁ := CategoryTheory.Iso.toLinearEquiv
    (K.homologyIsoSc' 0 1 0
      ((ComplexShape.up (ZMod 2)).prev_eq' (by decide))
      ((ComplexShape.up (ZMod 2)).next_eq' (by decide)) ≪≫
        (T₁.asIsoHomologyπ (by rfl)).symm ≪≫ T₁.moduleCatCyclesIso)
  have hk : Module.length R (LinearMap.lsmul R M x).ker = 0 := by
    rw [(isSMulRegular_iff_ker_lsmul_eq_bot M x).mp hx]
    exact Module.length_eq_zero
  unfold CategoryTheory.TwoPeriodicEndomorphism.multiplicity
    CategoryTheory.CochainComplex.multiplicity
  rw [e₀.length_eq, e₁.length_eq]
  change ((Module.length R (QuotSMulTop x M)).toNat : ℤ) -
    ((Module.length R (LinearMap.lsmul R M x).ker).toNat : ℤ) = _
  simp [hk]

/-- The regular one-dimensional length formula, before the CM specialization. -/
theorem length_quotSMulTop_eq_sum_minimalPrimes_of_isSMulRegular
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hx : IsSMulRegular M x) (hM : Module.supportDim R M = 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) {t : ℕ}
    (q : Fin t → PrimeSpectrum R) (hq_injective : Function.Injective q)
    (hq_minimal : ∀ i, Minimal (· ∈ Module.support R M) (q i))
    (hq_complete : ∀ p, Minimal (· ∈ Module.support R M) p → ∃ i, q i = p) :
    Module.length R (QuotSMulTop x M) =
      ∑ i, Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x})) *
        Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M) := by
  classical
  obtain ⟨hne, hs⟩ := support_eq_insert_range_of_dim_one M hM q hq_minimal hq_complete
  have he := CategoryTheory.TwoPeriodicEndomorphism.multiplicity_ofZeroScalar_eq_sum
    M x hM.le hMx q hq_injective hne hs
  rw [scalarMultiplicity_regular M x hx] at he
  simp_rw [ord_quotient_eq_length_sup] at he
  have heNat : (Module.length R (QuotSMulTop x M)).toNat =
      ∑ i, (Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x}))).toNat *
        (Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M)).toNat := by exact_mod_cast he
  have hfinite := finiteLength_of_supportDim_le_zero (QuotSMulTop x M) hMx
  have hcoeff : ∀ i, Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x})) ≠ ⊤ := by
    intro i
    have hsupp : Module.support R (QuotSMulTop x (R ⧸ (q i).asIdeal)) ⊆
        Module.support R (QuotSMulTop x M) := by
      intro p hp
      rw [Module.support_quotSMulTop] at hp ⊢
      refine ⟨Module.mem_support_mono ?_ (hq_minimal i).prop, hp.2⟩
      have hp' : p ∈ PrimeSpectrum.zeroLocus ((q i).asIdeal : Set R) := by
        simpa only [Module.support_eq_zeroLocus, Ideal.annihilator_quotient] using hp.1
      change (q i).asIdeal ≤ p.asIdeal
      exact SetLike.coe_subset_coe.mp (show ((q i).asIdeal : Set R) ⊆ (p.asIdeal : Set R) from hp')
    have hdim : Module.supportDim R (QuotSMulTop x (R ⧸ (q i).asIdeal)) ≤ 0 :=
      (Order.krullDim_le_of_strictMono (fun p => ⟨p.val, hsupp p.property⟩)
        (fun _ _ h => h)).trans hMx
    have hf := finiteLength_of_supportDim_le_zero (QuotSMulTop x (R ⧸ (q i).asIdeal)) hdim
    rw [← (principalQuotientEquiv (q i).asIdeal x).length_eq]
    exact Module.length_ne_top_iff.mpr hf
  calc
    Module.length R (QuotSMulTop x M) = ((Module.length R (QuotSMulTop x M)).toNat : ℕ∞) :=
      (ENat.coe_toNat (Module.length_ne_top_iff.mpr hfinite)).symm
    _ = ((∑ i, (Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x}))).toNat *
        (Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M)).toNat : ℕ) : ℕ∞) := congrArg Nat.cast heNat
    _ = _ := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.cast_mul, ENat.coe_toNat (hcoeff i),
        ENat.coe_toNat (length_atMinimal_ne_top M (q i) (hq_minimal i))]

theorem length_quotSMulTop_ne_top_of_supportDim_le_zero
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) :
    Module.length R (QuotSMulTop x M) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr
    (finiteLength_of_supportDim_le_zero (QuotSMulTop x M) hMx)

/-- The generic multiplicity of a finite module at a minimal support prime is finite. -/
theorem length_localizedAt_minimal_ne_top
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p : PrimeSpectrum R) (hp : Minimal (· ∈ Module.support R M) p) :
    Module.length (Localization.AtPrime p.asIdeal)
      (LocalizedModule.AtPrime p.asIdeal M) ≠ ⊤ :=
  length_atMinimal_ne_top M p hp

/-- Every component coefficient is finite when the principal module quotient has
zero-dimensional support. Minimality of the support prime is unnecessary here. -/
theorem length_sup_span_ne_top_of_mem_support
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0)
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R M) :
    Module.length R (R ⧸ (p.asIdeal ⊔ Ideal.span {x})) ≠ ⊤ := by
  have hsupp : Module.support R (QuotSMulTop x (R ⧸ p.asIdeal)) ⊆
      Module.support R (QuotSMulTop x M) := by
    intro q hq
    rw [Module.support_quotSMulTop] at hq ⊢
    refine ⟨Module.mem_support_mono ?_ hp, hq.2⟩
    have hle : q ∈ PrimeSpectrum.zeroLocus (p.asIdeal : Set R) := by
      simpa only [Module.support_eq_zeroLocus, Ideal.annihilator_quotient] using hq.1
    exact hle
  have hdim : Module.supportDim R (QuotSMulTop x (R ⧸ p.asIdeal)) ≤ 0 :=
    (Order.krullDim_le_of_strictMono (fun q => ⟨q.val, hsupp q.property⟩)
      (fun _ _ h => h)).trans hMx
  rw [← (principalQuotientEquiv p.asIdeal x).length_eq]
  exact length_quotSMulTop_ne_top_of_supportDim_le_zero (R ⧸ p.asIdeal) x hdim

/-- A regular parameter on a one-dimensional finite module has a zero-dimensional
principal quotient, including the zero quotient when the parameter is a unit. -/
theorem supportDim_quotSMulTop_le_zero_of_regular_dim_one
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hx : IsSMulRegular M x) (hM : Module.supportDim R M = 1) :
    Module.supportDim R (QuotSMulTop x M) ≤ 0 := by
  have hbound := Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes
    (M := M) (x := x) (fun p hp => hx.notMem_of_mem_minimalPrimes hp)
  rw [hM] at hbound
  exact ENat.WithBot.lt_add_one_iff.mp (ENat.WithBot.add_one_le_natCast_iff.mp hbound)

/-!  A form convenient for integer-valued cycle formulas.  The finiteness
assumption is explicit because `ENat.toNat` sends `⊤` to zero; callers should
discharge it from the finite-length hypotheses (as the preceding theorem does
internally). -/
theorem length_quotSMulTop_eq_sum_minimalPrimes_of_isSMulRegular_toNat
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hx : IsSMulRegular M x) (hM : Module.supportDim R M = 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) {t : ℕ}
    (q : Fin t → PrimeSpectrum R) (hq_injective : Function.Injective q)
    (hq_minimal : ∀ i, Minimal (· ∈ Module.support R M) (q i))
    (hq_complete : ∀ p, Minimal (· ∈ Module.support R M) p → ∃ i, q i = p)
    (hfinite : ∀ i, Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x})) *
        Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M) ≠ ⊤) :
    (Module.length R (QuotSMulTop x M)).toNat =
      ∑ i, (Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x}))).toNat *
        (Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M)).toNat := by
  have h := congrArg ENat.toNat
    (length_quotSMulTop_eq_sum_minimalPrimes_of_isSMulRegular M x hx hM hMx q
      hq_injective hq_minimal hq_complete)
  rw [ENat.toNat_sum (fun i _ ↦ hfinite i)] at h
  simpa only [ENat.toNat_mul] using h

theorem length_quotSMulTop_eq_sum_minimalPrimes_of_isSMulRegular_int
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hx : IsSMulRegular M x) (hM : Module.supportDim R M = 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) {t : ℕ}
    (q : Fin t → PrimeSpectrum R) (hq_injective : Function.Injective q)
    (hq_minimal : ∀ i, Minimal (· ∈ Module.support R M) (q i))
    (hq_complete : ∀ p, Minimal (· ∈ Module.support R M) p → ∃ i, q i = p)
    (hfinite : ∀ i, Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x})) *
        Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M) ≠ ⊤) :
    ((Module.length R (QuotSMulTop x M)).toNat : ℤ) =
      ∑ i, ((Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x}))).toNat : ℤ) *
        ((Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M)).toNat : ℤ) := by
  exact_mod_cast
    (length_quotSMulTop_eq_sum_minimalPrimes_of_isSMulRegular_toNat M x hx hM hMx q
      hq_injective hq_minimal hq_complete hfinite)

/-- The numerator/denominator length difference, with no Cohen--Macaulay or domain
assumption. All lengths are finite by the preceding lemmas, so `toNat` is faithful. -/
theorem length_quotSMulTop_sub_eq_sum_minimalPrimes_of_regular
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (a b : R) (ha : IsSMulRegular M a) (hb : IsSMulRegular M b)
    (hM : Module.supportDim R M = 1) {t : ℕ}
    (q : Fin t → PrimeSpectrum R) (hq_injective : Function.Injective q)
    (hq_minimal : ∀ i, Minimal (· ∈ Module.support R M) (q i))
    (hq_complete : ∀ p, Minimal (· ∈ Module.support R M) p → ∃ i, q i = p) :
    ((Module.length R (QuotSMulTop a M)).toNat : ℤ) -
      ((Module.length R (QuotSMulTop b M)).toNat : ℤ) =
      ∑ i, (((Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {a}))).toNat : ℤ) -
        ((Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {b}))).toNat : ℤ)) *
        ((Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M)).toNat : ℤ) := by
  have hfinite (x : R) (hx : IsSMulRegular M x) (i : Fin t) :
      Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x})) *
        Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M) ≠ ⊤ := by
    have hc := length_sup_span_ne_top_of_mem_support M x
      (supportDim_quotSMulTop_le_zero_of_regular_dim_one M x hx hM) (q i) (hq_minimal i).prop
    have hg := length_localizedAt_minimal_ne_top M (q i) (hq_minimal i)
    rw [← ENat.coe_toNat hc, ← ENat.coe_toNat hg, ← Nat.cast_mul]
    exact ENat.coe_ne_top _
  rw [length_quotSMulTop_eq_sum_minimalPrimes_of_isSMulRegular_int M a ha hM
      (supportDim_quotSMulTop_le_zero_of_regular_dim_one M a ha hM) q
      hq_injective hq_minimal hq_complete (hfinite a ha),
    length_quotSMulTop_eq_sum_minimalPrimes_of_isSMulRegular_int M b hb hM
      (supportDim_quotSMulTop_le_zero_of_regular_dim_one M b hb hM) q
      hq_injective hq_minimal hq_complete (hfinite b hb), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => (sub_mul _ _ _).symm)

end Module

namespace Module.CohenMacaulay

/-- If a Cohen–Macaulay module `M` has support dimension one and `M / xM` has support
dimension zero, its quotient length is the sum of the lengths of `R / (x, q)` weighted by
the lengths of `M` localized at the minimal support primes. -/
theorem length_quotSMulTop_eq_sum_minimalPrimes
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.CohenMacaulay R M]
    (x : R) (hM : Module.supportDim R M = 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) = 0) {t : ℕ}
    (q : Fin t → PrimeSpectrum R) (hq_injective : Function.Injective q)
    (hq_minimal : ∀ i, Minimal (· ∈ Module.support R M) (q i))
    (hq_complete : ∀ p, Minimal (· ∈ Module.support R M) p → ∃ i, q i = p) :
    Module.length R (QuotSMulTop x M) =
      ∑ i, Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x})) *
        Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M) := by
  exact Module.length_quotSMulTop_eq_sum_minimalPrimes_of_isSMulRegular M x
    (Module.CohenMacaulay.QuotSMulTop.isSMulRegular_of_dim_drop (by rw [hMx, hM]; rfl))
    hM hMx.le q hq_injective hq_minimal hq_complete

end Module.CohenMacaulay

namespace Ideal.Quotient

/-- If `x` acts regularly on `R / I` and `R / I` has dimension one, the length of
`R / (x, I)` is the sum of the lengths of `R / (x, q)` weighted by the lengths of
`(R / I)` localized at the minimal primes over `I`. -/
theorem length_sup_span_eq_sum_minimalPrimes
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (x : R) (hx : IsSMulRegular (R ⧸ I) x)
    (hdim : ringKrullDim (R ⧸ I) = 1) {n : ℕ}
    (q : Fin n → PrimeSpectrum R) (hq_injective : Function.Injective q)
    (hq_minimal : ∀ i, (q i).asIdeal ∈ I.minimalPrimes)
    (hq_complete : ∀ p : PrimeSpectrum R,
      p.asIdeal ∈ I.minimalPrimes → ∃ i, q i = p) :
    Module.length R (R ⧸ (I ⊔ Ideal.span {x})) =
      ∑ i, Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x})) *
        Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal (R ⧸ I)) := by
  have hM : Module.supportDim R (R ⧸ I) = 1 :=
    (Module.supportDim_quotient_eq_ringKrullDim I).trans hdim
  have hbound := Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes
    (M := R ⧸ I) (x := x) (fun p hp => hx.notMem_of_mem_minimalPrimes hp)
  rw [hM] at hbound
  have hMx : Module.supportDim R (QuotSMulTop x (R ⧸ I)) ≤ 0 :=
    ENat.WithBot.lt_add_one_iff.mp (ENat.WithBot.add_one_le_natCast_iff.mp hbound)
  have hminimal (p : PrimeSpectrum R) :
      Minimal (· ∈ Module.support R (R ⧸ I)) p ↔ p.asIdeal ∈ I.minimalPrimes := by
    simp only [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
    constructor
    · intro hp
      refine ⟨⟨p.isPrime, hp.prop⟩, ?_⟩
      intro J hJ hJp
      exact hp.le_of_le (y := ⟨J, hJ.1⟩) hJ.2 hJp
    · intro hp
      change Minimal (fun J : Ideal R => J.IsPrime ∧ I ≤ J) p.asIdeal at hp
      exact ⟨hp.1.2, fun r hr hrp => hp.le_of_le ⟨r.isPrime, hr⟩ hrp⟩
  have he := Module.length_quotSMulTop_eq_sum_minimalPrimes_of_isSMulRegular
    (R ⧸ I) x hx hM hMx q hq_injective
    (fun i => (hminimal _).mpr (hq_minimal i))
    (fun p hp => hq_complete p ((hminimal p).mp hp))
  rw [(Module.principalQuotientEquiv I x).length_eq] at he
  exact he

/-- Finiteness of the principal quotient in the regular one-dimensional formula. -/
theorem length_sup_span_ne_top_of_regular_dim_one
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (x : R) (hx : IsSMulRegular (R ⧸ I) x)
    (hdim : ringKrullDim (R ⧸ I) = 1) :
    Module.length R (R ⧸ (I ⊔ Ideal.span {x})) ≠ ⊤ := by
  rw [← (Module.principalQuotientEquiv I x).length_eq]
  exact Module.length_quotSMulTop_ne_top_of_supportDim_le_zero (R ⧸ I) x
    (Module.supportDim_quotSMulTop_le_zero_of_regular_dim_one (R ⧸ I) x hx
      ((Module.supportDim_quotient_eq_ringKrullDim I).trans hdim))

/-- Integer numerator/denominator length difference for a one-dimensional local quotient.
For `I = ⊥` this is the local ring formula. No domain or Cohen--Macaulay hypothesis is used. -/
theorem length_sup_span_sub_eq_sum_minimalPrimes
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (a b : R) (ha : IsSMulRegular (R ⧸ I) a)
    (hb : IsSMulRegular (R ⧸ I) b) (hdim : ringKrullDim (R ⧸ I) = 1) {n : ℕ}
    (q : Fin n → PrimeSpectrum R) (hq_injective : Function.Injective q)
    (hq_minimal : ∀ i, (q i).asIdeal ∈ I.minimalPrimes)
    (hq_complete : ∀ p : PrimeSpectrum R, p.asIdeal ∈ I.minimalPrimes → ∃ i, q i = p) :
    ((Module.length R (R ⧸ (I ⊔ Ideal.span {a}))).toNat : ℤ) -
      ((Module.length R (R ⧸ (I ⊔ Ideal.span {b}))).toNat : ℤ) =
      ∑ i, (((Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {a}))).toNat : ℤ) -
        ((Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {b}))).toNat : ℤ)) *
        ((Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal (R ⧸ I))).toNat : ℤ) := by
  have hM := (Module.supportDim_quotient_eq_ringKrullDim I).trans hdim
  have hminimal (p : PrimeSpectrum R) (hp : p.asIdeal ∈ I.minimalPrimes) :
      Minimal (· ∈ Module.support R (R ⧸ I)) p := by
    simp only [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
    change Minimal (fun J : Ideal R => J.IsPrime ∧ I ≤ J) p.asIdeal at hp
    exact ⟨hp.1.2, fun r hr hrp => hp.le_of_le ⟨r.isPrime, hr⟩ hrp⟩
  have hformula (x : R) (hx : IsSMulRegular (R ⧸ I) x) :
      ((Module.length R (R ⧸ (I ⊔ Ideal.span {x}))).toNat : ℤ) =
        ∑ i, ((Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x}))).toNat : ℤ) *
          ((Module.length (Localization.AtPrime (q i).asIdeal)
            (LocalizedModule.AtPrime (q i).asIdeal (R ⧸ I))).toNat : ℤ) := by
    have hf (i : Fin n) :
        Module.length R (R ⧸ ((q i).asIdeal ⊔ Ideal.span {x})) *
          Module.length (Localization.AtPrime (q i).asIdeal)
            (LocalizedModule.AtPrime (q i).asIdeal (R ⧸ I)) ≠ ⊤ := by
      have hc := Module.length_sup_span_ne_top_of_mem_support (R ⧸ I) x
        (Module.supportDim_quotSMulTop_le_zero_of_regular_dim_one (R ⧸ I) x hx hM)
        (q i) (hminimal (q i) (hq_minimal i)).prop
      have hg := Module.length_localizedAt_minimal_ne_top (R ⧸ I) (q i)
        (hminimal (q i) (hq_minimal i))
      rw [← ENat.coe_toNat hc, ← ENat.coe_toNat hg, ← Nat.cast_mul]
      exact ENat.coe_ne_top _
    have he := congrArg ENat.toNat
      (length_sup_span_eq_sum_minimalPrimes I x hx hdim q hq_injective hq_minimal hq_complete)
    rw [ENat.toNat_sum (fun i _ => hf i)] at he
    simp only [ENat.toNat_mul] at he
    exact_mod_cast he
  rw [hformula a ha, hformula b hb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => (sub_mul _ _ _).symm)

end Ideal.Quotient
