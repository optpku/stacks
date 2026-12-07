module

public import ReasLib.RingTheory.CohenMacaulay.Module.AssociatedPrime
public import ReasLib.RingTheory.Depth.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Scalar.Multiplicity

/-!
# Principal Quotients of Cohen--Macaulay Modules

This leaf owns the local one-step criterion for a principal quotient of a
Cohen--Macaulay module.  It separates the membership, regularity,
Cohen--Macaulayness, and depth conclusions so applications can use precisely
the part they need.
-/

@[expose] public section

open IsLocalRing
open scoped ENat Pointwise

universe u v

namespace Module.CohenMacaulay.QuotSMulTop

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- In a nonzero Cohen--Macaulay local module, a one-step support-dimension drop forces the
quotient parameter into the maximal ideal. -/
@[stacks 00N5 "Cohen-Macaulay principal quotient parameter"]
theorem mem_maximalIdeal_of_dim_drop [Module.CohenMacaulay R M] [Nontrivial M] {x : R}
    (hdim : Module.supportDim R (QuotSMulTop x M) + 1 = Module.supportDim R M) :
    x ∈ maximalIdeal R := by
  by_contra hx
  obtain ⟨u, hu⟩ := notMem_maximalIdeal.mp hx
  have htop : x • (⊤ : Submodule R M) = ⊤ := by
    subst x
    apply top_unique
    intro m hm
    apply (Submodule.mem_smul_pointwise_iff_exists m (u : R) ⊤).mpr
    exact ⟨u⁻¹ • m, trivial, by
      change u • (u⁻¹ • m) = m
      exact smul_inv_smul u m⟩
  haveI : Subsingleton (QuotSMulTop x M) := Submodule.Quotient.subsingleton_iff.mpr htop
  have hbot : Module.supportDim R M = ⊥ := by
    simpa only [Module.supportDim_eq_bot_of_subsingleton, WithBot.bot_add] using hdim.symm
  exact Module.supportDim_ne_bot_of_nontrivial R M hbot

/-- In a Cohen--Macaulay local module, a one-step support-dimension drop makes the
quotient parameter regular. -/
@[stacks 00N5 "Cohen-Macaulay principal quotient regularity"]
theorem isSMulRegular_of_dim_drop [Module.CohenMacaulay R M] {x : R}
    (hdim : Module.supportDim R (QuotSMulTop x M) + 1 = Module.supportDim R M) :
    IsSMulRegular M x := by
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    letI := hM
    exact fun _ _ _ => Subsingleton.elim _ _
  | inr hM =>
    letI := hM
    have hIM : maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ :=
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
        (maximalIdeal_le_jacobson (Module.annihilator R M))).symm
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt
      (Ideal.depth_lt_top_of_smul_top_ne_top (M := M) (maximalIdeal R) hIM))
    have hMd : Module.supportDim R M = (n : WithBot ℕ∞) := by
      rw [Module.CohenMacaulay.supportDim_eq_moduleDepth inferInstance]
      exact congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞)) hn.symm
    have hlt : Module.supportDim R (QuotSMulTop x M) < Module.supportDim R M := by
      rw [hMd] at hdim ⊢
      exact ENat.WithBot.add_one_le_natCast_iff.mp hdim.le
    by_contra hreg
    have hx : x ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R M]
      exact hreg
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    let P : PrimeSpectrum R := ⟨p, hp.1⟩
    have hP : P ∈ Module.support R (QuotSMulTop x M) := by
      rw [Module.support_quotSMulTop]
      exact ⟨(Module.CohenMacaulay.minimal_support_of_associatedPrime P hp).prop,
        Set.singleton_subset_iff.mpr hxp⟩
    have hle := Module.quotientDim_le_supportDim_of_mem P hP
    rw [Module.CohenMacaulay.quotientDim_eq_supportDim_of_associatedPrime p hp] at hle
    exact (not_le_of_gt hlt) hle

/-- In support dimension one, regularity follows directly from the finite scalar kernel
and Nakayama, without associated-prime dimension or depth-finiteness lemmas. -/
theorem isSMulRegular_of_supportDim_eq_one [Module.CohenMacaulay R M] {x : R}
    (hM : Module.supportDim R M = 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) : IsSMulRegular M x := by
  haveI : Nontrivial M := (Module.supportDim_ne_bot_iff_nontrivial R M).mp (by
    rw [hM]
    exact WithBot.coe_ne_bot)
  by_cases hx : x ∈ maximalIdeal R
  · have hq : Nontrivial (QuotSMulTop x M) := by
      apply Submodule.Quotient.nontrivial_iff.mpr
      exact (Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator
        ((maximalIdeal_le_jacobson (Module.annihilator R M)) hx)).symm
    have hq0 : Module.supportDim R (QuotSMulTop x M) = 0 := by
      apply le_antisymm hMx
      rw [← WithBot.coe_unbot _ (Module.supportDim_ne_bot_of_nontrivial R _)]
      exact WithBot.coe_le_coe.mpr bot_le
    exact isSMulRegular_of_dim_drop (by simpa [hq0, hM])
  · exact (notMem_maximalIdeal.mp hx).isSMulRegular M

/-- The principal quotient at a one-step support-dimension drop of a Cohen--Macaulay local
module is Cohen--Macaulay. -/
@[stacks 00N5 "Cohen-Macaulay principal quotient"]
theorem cohenMacaulay_of_dim_drop [Module.CohenMacaulay R M] {x : R}
    (hdim : Module.supportDim R (QuotSMulTop x M) + 1 = Module.supportDim R M) :
    Module.CohenMacaulay R (QuotSMulTop x M) := by
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    letI := hM
    infer_instance
  | inr hM =>
    letI := hM
    have hdepth := RingTheory.Sequence.IsSMulRegular.moduleDepth_quotSMulTop_eq_sub_one
      (isSMulRegular_of_dim_drop hdim) (mem_maximalIdeal_of_dim_drop hdim)
    refine { subsingleton_or_supportDim_eq_moduleDepth := Or.inr ?_ }
    rw [hdepth]
    cases hQ : Module.supportDim R (QuotSMulTop x M) with
    | bot =>
      have hbot : Module.supportDim R M = ⊥ := by
        simpa only [hQ, WithBot.bot_add] using hdim.symm
      exact (Module.supportDim_ne_bot_of_nontrivial R M hbot).elim
    | coe d =>
      have hd : d + 1 = moduleDepth R M := by
        apply WithBot.coe_injective
        calc
          ((d + 1 : ℕ∞) : WithBot ℕ∞) =
              Module.supportDim R (QuotSMulTop x M) + 1 := by rw [hQ]; rfl
          _ = Module.supportDim R M := hdim
          _ = .some (moduleDepth R M) :=
            Module.CohenMacaulay.supportDim_eq_moduleDepth inferInstance
      apply congrArg (fun e : ℕ∞ => (e : WithBot ℕ∞))
      symm
      rw [← hd]
      exact (ENat.addLECancellable_of_ne_top ENat.one_ne_top).add_tsub_cancel_right

/-- At a one-step support-dimension drop, the principal quotient lowers local module depth by
one. -/
@[stacks 00N5 "depth of a Cohen-Macaulay principal quotient"]
theorem moduleDepth_eq_sub_one_of_dim_drop [Module.CohenMacaulay R M] {x : R}
    (hdim : Module.supportDim R (QuotSMulTop x M) + 1 = Module.supportDim R M) :
    moduleDepth R (QuotSMulTop x M) = moduleDepth R M - 1 := by
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    letI := hM
    rw [moduleDepth_eq_top_of_subsingleton, moduleDepth_eq_top_of_subsingleton]
    simp
  | inr hM =>
    letI := hM
    exact RingTheory.Sequence.IsSMulRegular.moduleDepth_quotSMulTop_eq_sub_one
      (isSMulRegular_of_dim_drop hdim) (mem_maximalIdeal_of_dim_drop hdim)

/-- A regular element in the maximal ideal preserves Cohen--Macaulayness across its principal
module quotient. -/
@[stacks 0C6G "Cohen-Macaulayness across a principal quotient"]
theorem iff_cohenMacaulay_of_mem_maximalIdeal [Module.Finite R M] {x : R}
    (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x) :
    Module.CohenMacaulay R M ↔ Module.CohenMacaulay R (QuotSMulTop x M) := by
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    letI := hM
    exact iff_of_true inferInstance inferInstance
  | inr hM =>
    letI := hM
    have hdim := Module.supportDim_quotSMulTop_succ_eq_supportDim hreg hx
    constructor
    · intro hCM
      letI := hCM
      exact cohenMacaulay_of_dim_drop hdim
    · intro hCM
      haveI : Nontrivial (QuotSMulTop x M) := by
        apply (Module.supportDim_ne_bot_iff_nontrivial R _).mp
        intro hbot
        have : Module.supportDim R M = ⊥ := by
          simpa only [hbot, WithBot.bot_add] using hdim.symm
        exact Module.supportDim_ne_bot_of_nontrivial R M this
      have hpos : (1 : ℕ∞) ≤ moduleDepth R M := by
        change (1 : ℕ∞) ≤ (maximalIdeal R).regularSequenceDepth M
        rw [Ideal.depth_eq_sSup_lengths_of_smul_top_ne_top (maximalIdeal R) M
          (Module.maximalIdeal_smul_top_ne_top (R := R) (M := M))]
        refine le_sSup ⟨[x], ?_, ?_, by simp⟩
        · exact RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M
            (by simpa using hx)
            ((RingTheory.Sequence.isWeaklyRegular_singleton_iff M x).mpr hreg)
        · simpa using hx
      have hdepth := RingTheory.Sequence.IsSMulRegular.moduleDepth_quotSMulTop_eq_sub_one
        hreg hx
      refine { subsingleton_or_supportDim_eq_moduleDepth := Or.inr ?_ }
      rw [← hdim, hCM.supportDim_eq_moduleDepth, hdepth]
      change ((moduleDepth R M - 1 + 1 : ℕ∞) : WithBot ℕ∞) = _
      rw [tsub_add_cancel_of_le hpos]

end Module.CohenMacaulay.QuotSMulTop
