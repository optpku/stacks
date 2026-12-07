module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.Depth.RegularSequence
public import ReasLib.RingTheory.Depth.SupportDim
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Depth Bounds from Associated Primes

@stack 0BK4

An associated prime bounds the local depth by the Krull dimension of its
quotient.  The theorem is placed in `Module`, which keeps the mathematical
name short while making its owner explicit.
-/

@[expose] public section

open scoped ENat Pointwise
open RingTheory.Sequence IsLocalRing

universe u v

namespace Module

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsLocalRing R] in
/-- A minimal prime over `p + (x)` occurs in a principal quotient by a positive power.
The witness is obtained by localizing at that prime and applying Krull intersection. -/
private theorem inherit_associated_quotient_power
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (p q : Ideal R) (hp : p ∈ associatedPrimes R M)
    (hq : q ∈ (p ⊔ Ideal.span {x}).minimalPrimes) :
    ∃ n : ℕ, 0 < n ∧ q ∈ associatedPrimes R (QuotSMulTop (x ^ n) M) := by
  classical
  haveI : q.IsPrime := hq.isPrime
  let S := Localization.AtPrime q
  let N := LocalizedModule.AtPrime q M
  let f := LocalizedModule.mkLinearMap q.primeCompl M
  let a := algebraMap R S x
  have hmin : IsLocalRing.maximalIdeal S ∈
      ((p ⊔ Ideal.span {x}).map (algebraMap R S)).minimalPrimes := by
    rw [IsLocalization.minimalPrimes_map q.primeCompl S]
    change Ideal.under R (IsLocalRing.maximalIdeal S) ∈ (p ⊔ Ideal.span {x}).minimalPrimes
    simpa [S, Localization.AtPrime.under_maximalIdeal] using hq
  obtain ⟨hpPrime, m, hm⟩ := (isAssociatedPrime_iff (I := p) (M := M)).mp hp
  have hfm : f m ≠ 0 := by
    intro hzero
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff q.primeCompl f).mp hzero
    have hsp : (s : R) ∈ p := by
      rw [hm, Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact hs
    exact s.property (hq.le ((show p ≤ p ⊔ Ideal.span {x} from le_sup_left) hsp))
  have hxq : x ∈ q := hq.le ((show Ideal.span {x} ≤ p ⊔ Ideal.span {x} from le_sup_right) (Ideal.subset_span (by simp)))
  have ha : a ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S q x).mpr hxq
  have hJ : (Ideal.span {a} : Ideal S) ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
  have hnot : ¬ ∀ n : ℕ, f m ∈ (Ideal.span {a}) ^ n • (⊤ : Submodule S N) := by
    intro hall
    have he := (Ideal.span {a}).iInf_pow_smul_eq_bot_of_isLocalRing (M := N) hJ
    have hm' : f m ∈ (⨅ n : ℕ, (Ideal.span {a}) ^ n • (⊤ : Submodule S N)) := by
      simpa only [Submodule.mem_iInf] using hall
    rw [he] at hm'
    exact hfm hm'
  push Not at hnot
  obtain ⟨n, hn⟩ := hnot
  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  have hn' : f m ∉ (algebraMap R S (x ^ n)) • (⊤ : Submodule S N) := by
    have he : (Ideal.span {a}) ^ n • (⊤ : Submodule S N) = a ^ n • ⊤ := by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    rw [he] at hn
    simpa only [map_pow, a] using hn
  let T := QuotSMulTop (algebraMap R S (x ^ n)) N
  let z : T := Submodule.Quotient.mk (f m)
  have hz : z ≠ 0 := by
    intro he
    exact hn' ((Submodule.Quotient.mk_eq_zero _).mp he)
  obtain ⟨P, hP, hzP⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing S z hz
  haveI : P.IsPrime := hP.isPrime
  have hpP : p.map (algebraMap R S) ≤ P := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    apply hzP
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change algebraMap R S r • (Submodule.Quotient.mk (f m) : T) = 0
    rw [← Submodule.Quotient.mk_smul, algebraMap_smul, ← f.map_smul]
    have hrm : r • m = 0 := by
      simpa only [hm, Submodule.mem_colon_singleton, Submodule.mem_bot] using hr
    rw [hrm, f.map_zero, Submodule.Quotient.mk_zero]
  have haPow : a ^ n ∈ P := by
    apply hzP
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change a ^ n • (Submodule.Quotient.mk (f m) : T) = 0
    have hpow : algebraMap R S (x ^ n) = a ^ n := map_pow _ _ _
    rw [← hpow, ← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.smul_mem_pointwise_smul (f m) (algebraMap R S (x ^ n)) ⊤ trivial
  have haP : a ∈ P := hP.isPrime.mem_of_pow_mem n haPow
  have hIP : (p ⊔ Ideal.span {x}).map (algebraMap R S) ≤ P := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    exact sup_le hpP (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haP))
  change Minimal (fun J : Ideal S => J.IsPrime ∧
    (p ⊔ Ideal.span {x}).map (algebraMap R S) ≤ J) (IsLocalRing.maximalIdeal S) at hmin
  have hPeq : P = IsLocalRing.maximalIdeal S := le_antisymm
    (IsLocalRing.le_maximalIdeal hP.isPrime.ne_top)
    (hmin.le_of_le ⟨hP.isPrime, hIP⟩ (IsLocalRing.le_maximalIdeal hP.isPrime.ne_top))
  have hmax : IsLocalRing.maximalIdeal S ∈ associatedPrimes S T := hPeq ▸ hP
  have hf := IsLocalizedModule.isBaseChange q.primeCompl S f
  let e := (QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop (x ^ n) M S).symm.trans
    (QuotSMulTop.congr (algebraMap R S (x ^ n)) hf.equiv)
  let fn : QuotSMulTop (x ^ n) M →ₗ[R] T :=
    e.toLinearMap.restrictScalars R ∘ₗ TensorProduct.mk R S (QuotSMulTop (x ^ n) M) 1
  have hfn : IsBaseChange S fn := IsBaseChange.of_equiv e (fun _ => by simp [fn])
  letI : IsLocalizedModule q.primeCompl fn :=
    (isLocalizedModule_iff_isBaseChange q.primeCompl S fn).mpr hfn
  have heq := Module.associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
    q.primeCompl S fn
  have hglobal : Ideal.under R (IsLocalRing.maximalIdeal S) ∈
      associatedPrimes R (QuotSMulTop (x ^ n) M) := by
    change IsLocalRing.maximalIdeal S ∈
      (Ideal.comap (algebraMap R S)) ⁻¹' associatedPrimes R (QuotSMulTop (x ^ n) M)
    rw [heq]
    exact hmax
  exact ⟨n, hnpos, by simpa [S, Localization.AtPrime.under_maximalIdeal] using hglobal⟩

/-- Replacing the first entry by a positive power preserves a local regular sequence. -/
private theorem power_first_regular
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (rs : List R) (h : IsRegular M (x :: rs)) (n : ℕ) (hn : 0 < n) :
    IsRegular M ((x ^ n) :: rs) := by
  haveI := h.nontrivial
  have hmax : ∀ r ∈ x :: rs, r ∈ IsLocalRing.maximalIdeal R := by
    intro r hr
    have hproper : Ideal.ofList (x :: rs) ≠ ⊤ := by
      intro he
      exact h.top_ne_smul (by rw [he, Submodule.top_smul])
    exact IsLocalRing.le_maximalIdeal hproper (Ideal.subset_span hr)
  have hrot : IsRegular M (rs ++ [x]) := IsLocalRing.isRegular_of_perm h
    (by simpa using (show ([x] ++ rs).Perm (rs ++ [x]) from List.perm_append_comm))
  obtain ⟨hrs, hx⟩ := (isWeaklyRegular_append_iff M rs [x]).mp hrot.toIsWeaklyRegular
  have hxpow : IsWeaklyRegular (M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M))) [x ^ n] :=
    (isWeaklyRegular_singleton_iff _ _).mpr
      (IsSMulRegular.pow n ((isWeaklyRegular_singleton_iff _ _).mp hx))
  have hnew := (isWeaklyRegular_append_iff M rs [x ^ n]).mpr ⟨hrs, hxpow⟩
  have hparam : ∀ r ∈ rs ++ [x ^ n], r ∈ IsLocalRing.maximalIdeal R := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hmax r (List.mem_cons_of_mem x hr)
    · have he : r = x ^ n := List.mem_singleton.mp hr
      rw [he]
      exact Ideal.pow_mem_of_mem _ (hmax x List.mem_cons_self) n hn
  have hweak : IsWeaklyRegular M ((x ^ n) :: rs) :=
    IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hnew
      (show (rs ++ [x ^ n]).Perm ([x ^ n] ++ rs) from List.perm_append_comm) hparam
  apply IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M _ hweak
  intro r hr
  apply hparam r
  rcases List.mem_cons.mp hr with he | hr'
  · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr he))
  · exact List.mem_append.mpr (Or.inl hr')

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem quotientDim_eq_coheight (p : PrimeSpectrum R) :
    ringKrullDim (R ⧸ p.asIdeal) = (Order.coheight p : WithBot ℕ∞) := by
  rw [ringKrullDim_quotient]
  change Order.krullDim (Set.Ici p) = _
  exact (Order.coheight_eq_krullDim_Ici p).symm

/-- Regular-sequence length is bounded by every associated-prime quotient dimension. -/
private theorem regular_length_le_dim_associated
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p : PrimeSpectrum R) (hp : p.asIdeal ∈ associatedPrimes R M)
    (rs : List R) (hrs : IsRegular M rs) :
    (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p.asIdeal) := by
  induction rs generalizing M p with
  | nil =>
    rw [quotientDim_eq_coheight]
    exact WithBot.coe_le_coe.mpr zero_le
  | cons x xs ih =>
    have hxreg := ((isRegular_cons_iff M x xs).mp hrs).1
    have hxnot : x ∉ p.asIdeal := by
      intro hxp
      have h : x ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) :=
        Set.mem_iUnion₂_of_mem hp hxp
      rw [biUnion_associatedPrimes_eq_compl_regular R M] at h
      exact h hxreg
    have hxmax : x ∈ IsLocalRing.maximalIdeal R := by
      have hproper : Ideal.ofList (x :: xs) ≠ ⊤ := by
        intro he
        exact hrs.top_ne_smul (by rw [he, Submodule.top_smul])
      exact IsLocalRing.le_maximalIdeal hproper (Ideal.subset_span List.mem_cons_self)
    have hbound : p.asIdeal ⊔ Ideal.span {x} ≤ IsLocalRing.maximalIdeal R :=
      sup_le (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxmax))
    obtain ⟨q, hq, hqmax⟩ := Ideal.exists_minimalPrimes_le
      (I := p.asIdeal ⊔ Ideal.span {x}) (J := IsLocalRing.maximalIdeal R) hbound
    obtain ⟨n, hn, hqass⟩ := inherit_associated_quotient_power M x p.asIdeal q hp hq
    have hpower := power_first_regular M x xs hrs n hn
    have htail := ((isRegular_cons_iff M (x ^ n) xs).mp hpower).2
    let Q : PrimeSpectrum R := ⟨q, hq.isPrime⟩
    have hIH := ih (M := QuotSMulTop (x ^ n) M) Q hqass htail
    have hxq : x ∈ q := hq.le ((show Ideal.span {x} ≤ p.asIdeal ⊔ Ideal.span {x} from le_sup_right) (Ideal.subset_span (by simp)))
    have hpqle : p.asIdeal ≤ q := le_trans le_sup_left hq.le
    have hpq : p < Q := lt_of_le_of_ne (show p ≤ Q from hpqle)
      (fun he => hxnot (by rw [he]; exact hxq))
    have hdim : ringKrullDim (R ⧸ Q.asIdeal) + 1 ≤ ringKrullDim (R ⧸ p.asIdeal) := by
      rw [quotientDim_eq_coheight, quotientDim_eq_coheight]
      exact WithBot.coe_le_coe.mpr (Order.coheight_add_one_le hpq)
    simpa only [List.length_cons, Nat.cast_add_one] using
      (add_le_add hIH (le_refl (1 : WithBot ℕ∞))).trans hdim

end

/-- Lemma 10.72.9, tag `0BK4`: the depth of a finite module over a
Noetherian local ring is bounded by the dimension of every associated-prime
quotient. -/
@[stacks 0BK4]
theorem depth_le_krullDim_quotient {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (p : Ideal R) (hp : p ∈ associatedPrimes R M) :
    .some (moduleDepth R M) ≤ ringKrullDim (R ⧸ p) := by
  classical
  let P : PrimeSpectrum R := ⟨p, hp.isPrime⟩
  have hpS : P ∈ Module.support R M := by
    apply Module.mem_support_iff_of_finite.mpr
    simpa only [Submodule.annihilator_top] using hp.annihilator_le
  haveI : Nontrivial M := (Module.nonempty_support_iff (R := R)).mp ⟨P, hpS⟩
  have hIM : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator R M))).symm
  change (moduleDepth R M : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P.asIdeal)
  rw [quotientDim_eq_coheight]
  apply WithBot.coe_le_coe.mpr
  change (IsLocalRing.maximalIdeal R).regularSequenceDepth M ≤ Order.coheight P
  rw [Ideal.regularSequenceDepth, if_neg hIM]
  refine sSup_le ?_
  rintro d ⟨rs, hrs, hrsI, rfl⟩
  have hle := regular_length_le_dim_associated M P hp rs hrs
  rw [quotientDim_eq_coheight] at hle
  exact WithBot.coe_le_coe.mp hle


end Module
