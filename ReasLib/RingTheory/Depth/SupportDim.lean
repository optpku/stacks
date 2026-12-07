module

public import Mathlib.RingTheory.KrullDimension.Regular
public import ReasLib.RingTheory.Depth
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Regular.Flat

/-!
# Depth and Support Dimension

@stack 00LK
@stack 0AUJ

This leaf owns the comparison between module depth and support dimension and
the resulting finiteness criterion for ideal depth.
-/

@[expose] public section

open scoped ENat

universe u v

namespace Module

/-- A prime in the support of a module gives an upper bound on the dimension of its quotient. -/
@[stacks 00LK "support-dimension quotient upper bound"]
theorem quotientDim_le_supportDim_of_mem
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R M) :
    ringKrullDim (R ⧸ p.asIdeal) ≤ Module.supportDim R M := by
  rw [ringKrullDim_quotient]
  exact Order.krullDim_le_of_strictMono
    (fun q => ⟨q.val, Module.mem_support_mono (show p ≤ q.val from q.property) hp⟩)
    (fun _ _ h => h)

/-- A regular sequence on a finite local module cannot be longer than its support dimension. -/
private theorem regular_length_le_supportDim
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {rs : List R} (hrs : RingTheory.Sequence.IsRegular M rs) :
    (rs.length : WithBot ℕ∞) ≤ Module.supportDim R M := by
  haveI := hrs.quot_ofList_smul_nontrivial
  have hnonneg : (0 : WithBot ℕ∞) ≤
      Module.supportDim R (M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M))) :=
    Order.krullDim_nonneg_iff.mpr
      (Module.nonempty_support_of_nontrivial (R := R)
        (M := M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M)))).to_subtype
  calc
    (rs.length : WithBot ℕ∞) = 0 + rs.length := (zero_add _).symm
    _ ≤ Module.supportDim R (M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M))) +
        rs.length := add_le_add hnonneg (le_refl (rs.length : WithBot ℕ∞))
    _ = Module.supportDim R M := Module.supportDim_add_length_eq_supportDim_of_isRegular rs hrs

/-- Lemma 10.72.3, tag `00LK`: the local depth of a nonzero finite module is
bounded by the dimension of its support. -/
@[stacks 00LK]
theorem depth_le_supportDim {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] :
    .some (moduleDepth R M) ≤ supportDim R M := by
  classical
  have hIM : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator R M))).symm
  cases hdim : supportDim R M with
  | bot => exact (Module.supportDim_ne_bot_of_nontrivial R M hdim).elim
  | coe d =>
    apply WithBot.coe_le_coe.mpr
    change (IsLocalRing.maximalIdeal R).regularSequenceDepth M ≤ d
    rw [Ideal.regularSequenceDepth, if_neg hIM]
    refine sSup_le ?_
    rintro e ⟨rs, hrs, hrsI, rfl⟩
    have hle := regular_length_le_supportDim hrs
    rw [hdim] at hle
    exact WithBot.coe_le_coe.mp hle

end Module

namespace Ideal

/-- Lemma 10.72.4, tag `0AUJ`: the depth of a finite module with respect to
an ideal not generating the whole module is finite. -/
@[stacks 0AUJ]
theorem depth_lt_top_of_smul_top_ne_top {R : Type u} [CommRing R]
    [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R)
    (hIM : I • (⊤ : Submodule R M) ≠ ⊤) :
    I.regularSequenceDepth M < ⊤ := by
  classical
  let Q := M ⧸ (I • (⊤ : Submodule R M))
  haveI : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hIM
  obtain ⟨p, hp⟩ := Module.nonempty_support_of_nontrivial (R := R) (M := Q)
  have hp' : p ∈ Module.support R M ∧ I ≤ p.asIdeal := by
    simpa only [Q, Module.support_quotient, Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus,
      SetLike.coe_subset_coe] using hp
  let S := Localization.AtPrime p.asIdeal
  let N := LocalizedModule.AtPrime p.asIdeal M
  haveI : Nontrivial N := (Module.mem_support_iff.mp hp'.1)
  have hfinite : moduleDepth S N < ⊤ := by
    have h : ((moduleDepth S N : ℕ∞) : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) :=
      (Module.depth_le_supportDim (R := S) (M := N)).trans_lt
        ((Module.supportDim_le_ringKrullDim S N).trans_lt (ringKrullDim_lt_top (R := S)))
    exact WithBot.coe_lt_coe.mp h
  apply lt_of_le_of_lt _ hfinite
  rw [Ideal.regularSequenceDepth, if_neg hIM]
  refine sSup_le ?_
  rintro d ⟨rs, hrs, hrsI, rfl⟩
  have hmem : ∀ r ∈ rs, r ∈ p.asIdeal := fun r hr => hp'.2 (hrsI (Ideal.subset_span hr))
  have hregS := hrs.toIsWeaklyRegular.isRegular_of_isLocalizedModule_of_mem
    S p.asIdeal (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) hmem
  have hNS : IsLocalRing.maximalIdeal S • (⊤ : Submodule S N) ≠ ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator S N))).symm
  change (rs.length : ℕ∞) ≤ (IsLocalRing.maximalIdeal S).regularSequenceDepth N
  rw [Ideal.regularSequenceDepth, if_neg hNS]
  have hparam : Ideal.ofList (rs.map (algebraMap R S)) ≤ IsLocalRing.maximalIdeal S := by
    apply Ideal.span_le.mpr
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S p.asIdeal r).mpr (hmem r hr)
  simpa only [List.length_map] using
    (le_sSup ⟨rs.map (algebraMap R S), hregS, hparam, rfl⟩ :
      ((rs.map (algebraMap R S)).length : ℕ∞) ≤
        sSup ((IsLocalRing.maximalIdeal S).regularSequenceLengths N))

end Ideal
