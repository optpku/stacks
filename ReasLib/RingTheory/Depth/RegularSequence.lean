module

public import ReasLib.RingTheory.Depth.Exact
public import Mathlib.RingTheory.KrullDimension.Regular

import ReasLib.RingTheory.Depth.IdealExact
import ReasLib.RingTheory.Depth.SupportDim
import Mathlib.RingTheory.Regular.Category

/-!
# Depth and Regular Sequences

This leaf records the one-step depth formula and the existence of maximal
regular-sequence extensions.  Maximal-ideal containment is separated as a
general local-ring lemma with no finiteness or Noetherian assumptions.
-/

@[expose] public section

open RingTheory.Sequence IsLocalRing
open scoped ENat Pointwise

universe u v

namespace RingTheory.Sequence

private theorem regular_take_for_depth {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {rs : List R} (hreg : IsRegular M rs) (n : ℕ) :
    IsRegular M (rs.take n) := by
  have hle : Ideal.ofList (rs.take n) ≤ Ideal.ofList rs :=
    Ideal.span_mono (fun _ hx => List.mem_of_mem_take hx)
  refine ⟨?_, ?_⟩
  · have hsplit : IsWeaklyRegular M (rs.take n ++ rs.drop n) := by
      simpa using hreg.toIsWeaklyRegular
    exact ((isWeaklyRegular_append_iff M _ _).mp hsplit).1
  · intro heq
    apply hreg.top_ne_smul
    apply le_antisymm _ le_top
    calc
      ⊤ = Ideal.ofList (rs.take n) • (⊤ : Submodule R M) := heq
      _ ≤ Ideal.ofList rs • ⊤ := Submodule.smul_mono_left hle

private theorem exists_regular_of_nat_le_sSup {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Nontrivial M] (I : Ideal R) (n : ℕ)
    (hn : (n : ℕ∞) ≤ sSup (I.regularSequenceLengths M)) :
    ∃ rs : List R, IsRegular M rs ∧ Ideal.ofList rs ≤ I ∧ rs.length = n := by
  cases n with
  | zero => exact ⟨[], IsRegular.nil R M, by simp, rfl⟩
  | succ n =>
    have hlt : (n : ℕ∞) < sSup (I.regularSequenceLengths M) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hn
    obtain ⟨d, hd, hnd⟩ := lt_sSup_iff.mp hlt
    rcases hd with ⟨rs, hreg, hrs, rfl⟩
    have hlen : n + 1 ≤ rs.length := Nat.succ_le_of_lt (by exact_mod_cast hnd)
    refine ⟨rs.take (n + 1), regular_take_for_depth hreg _, ?_, ?_⟩
    · exact (Ideal.span_mono (fun _ hx => List.mem_of_mem_take hx)).trans hrs
    · simpa [List.length_take, Nat.min_eq_left hlen]

private theorem length_le_depth_for_regular {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R) {rs : List R}
    (hreg : IsRegular M rs) (hrsI : Ideal.ofList rs ≤ I) :
    (rs.length : ℕ∞) ≤ I.regularSequenceDepth M := by
  classical
  by_cases hIM : I • (⊤ : Submodule R M) = ⊤
  · rw [Ideal.depth_eq_top_of_smul_top _ _ hIM]
    exact le_top
  · rw [Ideal.depth_eq_sSup_lengths_of_smul_top_ne_top _ _ hIM]
    exact le_sSup ⟨rs, hreg, hrsI, rfl⟩

private theorem ideal_smul_top_quot_ne_top_for_depth {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R)
    (hIM : I • (⊤ : Submodule R M) ≠ ⊤) {x : R} (hx : x ∈ I) :
    I • (⊤ : Submodule R (QuotSMulTop x M)) ≠ ⊤ := by
  intro hquot
  have hxle : x • (⊤ : Submodule R M) ≤ I • ⊤ := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem I).mpr hx)
  have hcomap := Submodule.comap_smul_top_of_surjective I
    (x • (⊤ : Submodule R M)).mkQ (Submodule.mkQ_surjective _)
  rw [hquot, Submodule.comap_top, Submodule.ker_mkQ, sup_eq_left.mpr hxle] at hcomap
  exact hIM hcomap.symm

private theorem depth_quot_le_sub_one_for_regular {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R)
    (hIM : I • (⊤ : Submodule R M) ≠ ⊤) {x : R} (hx : x ∈ I)
    (hreg : IsSMulRegular M x) :
    I.regularSequenceDepth (QuotSMulTop x M) ≤ I.regularSequenceDepth M - 1 := by
  rw [Ideal.depth_eq_sSup_lengths_of_smul_top_ne_top _ _
    (ideal_smul_top_quot_ne_top_for_depth I hIM hx)]
  refine sSup_le ?_
  rintro d ⟨rs, hrs, hrsI, rfl⟩
  apply ENat.le_sub_of_add_le_right ENat.one_ne_top
  rw [Ideal.depth_eq_sSup_lengths_of_smul_top_ne_top _ _ hIM]
  have hcons : IsRegular M (x :: rs) := IsRegular.cons hreg hrs
  have hconsI : Ideal.ofList (x :: rs) ≤ I := by
    rw [Ideal.ofList_cons]
    exact sup_le ((Ideal.span_singleton_le_iff_mem I).mpr hx) hrsI
  simpa using (le_sSup ⟨x :: rs, hcons, hconsI, rfl⟩ :
    ((x :: rs).length : ℕ∞) ≤ sSup (I.regularSequenceLengths M))

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

namespace IsSMulRegular

/-- Quotienting a finite module by a regular element of the maximal ideal lowers
the local module depth by one. -/
@[stacks 090R "depth after a regular element"]
theorem moduleDepth_quotSMulTop_eq_sub_one [IsNoetherianRing R]
    [Module.Finite R M] {x : R} (hreg : IsSMulRegular M x)
    (hx : x ∈ maximalIdeal R) :
    moduleDepth R (QuotSMulTop x M) = moduleDepth R M - 1 := by
  classical
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    letI := hM
    rw [moduleDepth_eq_top_of_subsingleton, moduleDepth_eq_top_of_subsingleton]
    simp
  | inr hM =>
    letI := hM
    have hIM : maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ :=
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
        (maximalIdeal_le_jacobson (Module.annihilator R M))).symm
    apply le_antisymm (depth_quot_le_sub_one_for_regular (maximalIdeal R) hIM hx hreg)
    haveI : Module.Finite R ((ModuleCat.of R M).smulShortComplex x).X₁ := by
      change Module.Finite R M
      infer_instance
    haveI : Module.Finite R ((ModuleCat.of R M).smulShortComplex x).X₃ := by
      change Module.Finite R (QuotSMulTop x M)
      infer_instance
    have h : moduleDepth R (QuotSMulTop x M) ≥
        min (moduleDepth R M) (moduleDepth R M - 1) :=
      (hreg.smulShortComplex_shortExact (M := ModuleCat.of R M)).moduleDepth_right_ge_min
    simpa only [min_eq_right tsub_le_self] using h

end IsSMulRegular

namespace IsRegular

/-- Every regular sequence on a finite module over a Noetherian local ring
extends to one realizing the module depth. -/
@[stacks 090R "regular sequence realizing depth"]
theorem exists_append_eq_moduleDepth [IsNoetherianRing R] [Module.Finite R M]
    {rs : List R} (hreg : IsRegular M rs) :
    ∃ rs' : List R,
      IsRegular M (rs ++ rs') ∧ moduleDepth R M = (rs ++ rs').length := by
  induction rs generalizing M with
  | nil =>
    haveI := hreg.nontrivial
    have hIM : maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ :=
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
        (maximalIdeal_le_jacobson (Module.annihilator R M))).symm
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
      (ne_of_lt (Ideal.depth_lt_top_of_smul_top_ne_top (maximalIdeal R) hIM))
    have hnle : (n : ℕ∞) ≤ sSup ((maximalIdeal R).regularSequenceLengths M) := by
      rw [← Ideal.depth_eq_sSup_lengths_of_smul_top_ne_top _ _ hIM]
      exact hn.le
    obtain ⟨ys, hys, _, hlen⟩ := exists_regular_of_nat_le_sSup (maximalIdeal R) n hnle
    exact ⟨ys, by simpa using hys, by simpa [hlen] using hn.symm⟩
  | cons x xs ih =>
    have hproper : Ideal.ofList (x :: xs) ≠ ⊤ := by
      intro htop
      exact hreg.top_ne_smul (by rw [htop, Submodule.top_smul])
    have hmem := le_maximalIdeal hproper
    have hxmem : x ∈ maximalIdeal R := hmem (Ideal.subset_span (by simp))
    obtain ⟨hxreg, hxs⟩ := (isRegular_cons_iff M x xs).mp hreg
    obtain ⟨ys, hys, hlen⟩ := ih hxs
    have hpos : (1 : ℕ∞) ≤ moduleDepth R M :=
      (show (1 : ℕ∞) ≤ (x :: xs).length by simp).trans
        (length_le_depth_for_regular (maximalIdeal R) hreg hmem)
    refine ⟨ys, by simpa using IsRegular.cons hxreg hys, ?_⟩
    calc
      moduleDepth R M = moduleDepth R (QuotSMulTop x M) + 1 := by
        rw [hxreg.moduleDepth_quotSMulTop_eq_sub_one hxmem, tsub_add_cancel_of_le hpos]
      _ = ((xs ++ ys).length : ℕ∞) + 1 := by rw [hlen]
      _ = ((x :: xs ++ ys).length : ℕ∞) := by simp

/-- A regular sequence over a local ring is contained in the maximal ideal. -/
@[stacks 090R "regular sequence lies in the maximal ideal"]
theorem ofList_le_maximalIdeal {rs : List R} (hreg : IsRegular M rs) :
    Ideal.ofList rs ≤ maximalIdeal R := by
  apply le_maximalIdeal
  intro htop
  exact hreg.top_ne_smul (by rw [htop, Submodule.top_smul])

/-- A regular sequence in a local ring has every prefix inside the maximal
ideal, so the corresponding prefix quotient is again local. -/
theorem isLocalRing_quotient_take {rs : List R}
    (hreg : IsRegular R rs) (i : ℕ) :
    IsLocalRing (R ⧸ Ideal.ofList (rs.take i)) := by
  have hle : Ideal.ofList (rs.take i) ≤ maximalIdeal R :=
    (Ideal.span_mono (by
      intro x hx
      exact List.mem_of_mem_take hx)).trans hreg.ofList_le_maximalIdeal
  haveI : Nontrivial (R ⧸ Ideal.ofList (rs.take i)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal R).ne_top hle)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- A finite module's regular sequence has length bounded by its local depth. -/
@[stacks 00N4 "regular-sequence depth bound"]
theorem length_le_moduleDepth [Module.Finite R M] {rs : List R}
    (hreg : IsRegular M rs) :
    (rs.length : ℕ∞) ≤ moduleDepth R M := by
  classical
  change (rs.length : ℕ∞) ≤ (maximalIdeal R).regularSequenceDepth M
  by_cases hIM : maximalIdeal R • (⊤ : Submodule R M) = ⊤
  · rw [Ideal.depth_eq_top_of_smul_top _ _ hIM]
    exact le_top
  · rw [Ideal.depth_eq_sSup_lengths_of_smul_top_ne_top _ _ hIM]
    exact le_sSup ⟨rs, hreg, hreg.ofList_le_maximalIdeal, rfl⟩

end IsRegular

end RingTheory.Sequence

namespace RingTheory.Sequence.IsRegular

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- A regular sequence in a Noetherian local ring cannot be longer than the ring dimension. -/
@[stacks 00OB "regular-sequence dimension bound"]
theorem length_le_ringKrullDim {xs : List R} (hreg : IsRegular R xs) :
    xs.length ≤ ringKrullDim R := by
  haveI := hreg.nontrivial
  haveI : Nontrivial (R ⧸ Ideal.ofList xs) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal R).ne_top hreg.ofList_le_maximalIdeal)
  rw [← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular xs hreg]
  exact le_add_of_nonneg_left (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ Ideal.ofList xs))

end RingTheory.Sequence.IsRegular

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- A nonzero finite module over a local ring is not generated by the maximal
ideal. -/
theorem maximalIdeal_smul_top_ne_top [Module.Finite R M] [Nontrivial M] :
    maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ := by
  exact (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (maximalIdeal_le_jacobson (Module.annihilator R M))).symm

/-- A nonzero finite module over a local ring has depth zero exactly when the
maximal ideal contains no regular element on the module. -/
theorem moduleDepth_eq_zero_iff_no_isSMulRegular [Module.Finite R M]
    [Nontrivial M] :
    moduleDepth R M = 0 ↔ ¬ ∃ x ∈ maximalIdeal R, IsSMulRegular M x := by
  rw [show moduleDepth R M = sSup (Ideal.regularSequenceLengths (maximalIdeal R) M) from
    Ideal.depth_eq_sSup_lengths_of_smul_top_ne_top _ _ maximalIdeal_smul_top_ne_top]
  constructor
  · intro hdepth ⟨x, hx, hxreg⟩
    have hge : (1 : ℕ∞) ≤ sSup (Ideal.regularSequenceLengths (maximalIdeal R) M) := by
      refine le_sSup ⟨[x], ?_, ?_, by simp⟩
      · exact IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M
          (by simpa using hx) ((isWeaklyRegular_singleton_iff M x).2 hxreg)
      · simpa using hx
    exact (Order.one_le_iff_ne_zero.1 hge) hdepth
  · intro hno
    apply le_antisymm _ bot_le
    refine sSup_le ?_
    rintro d ⟨rs, hreg, hmem, rfl⟩
    cases rs with
    | nil => simp
    | cons x xs =>
      exact (hno ⟨x, hmem (Ideal.subset_span (by simp)),
        ((isRegular_cons_iff M x xs).1 hreg).1⟩).elim

/-- Nonzero depth of a nonzero finite module over a local ring yields a regular
element in the maximal ideal. -/
theorem exists_isSMulRegular_of_moduleDepth_ne_zero [Module.Finite R M]
    [Nontrivial M] (hdepth : moduleDepth R M ≠ 0) :
    ∃ x ∈ maximalIdeal R, IsSMulRegular M x := by
  by_contra hno
  exact hdepth (moduleDepth_eq_zero_iff_no_isSMulRegular.mpr hno)

/-- A finite value of local module depth is realized by a regular sequence in
the maximal ideal. -/
theorem exists_isRegular_of_moduleDepth_eq {n : ℕ}
    (hdepth : moduleDepth R M = n) :
    ∃ rs : List R, IsRegular M rs ∧
      Ideal.ofList rs ≤ maximalIdeal R ∧ rs.length = n := by
  classical
  change (maximalIdeal R).regularSequenceDepth M = n at hdepth
  have hIM : maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ := by
    intro hIM
    rw [Ideal.depth_eq_top_of_smul_top _ _ hIM] at hdepth
    exact ENat.top_ne_coe n hdepth
  haveI : Nontrivial (M ⧸ (maximalIdeal R • (⊤ : Submodule R M))) :=
    Submodule.Quotient.nontrivial_iff.mpr hIM
  haveI : Nontrivial M :=
    (Submodule.mkQ_surjective (maximalIdeal R • (⊤ : Submodule R M))).nontrivial
  apply exists_regular_of_nat_le_sSup (maximalIdeal R) n
  rw [← Ideal.depth_eq_sSup_lengths_of_smul_top_ne_top _ _ hIM, hdepth]

end Module

namespace Ideal

variable {R : Type u} [CommRing R]

/-- For a finite module, ideal depth is the supremum of the lengths of weakly
regular sequences contained in the ideal. -/
@[stacks 0AUI]
theorem depth_eq_sSup_lengths_of_isWeaklyRegular (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    I.regularSequenceDepth M = sSup {d : ℕ∞ | ∃ rs : List R,
      IsWeaklyRegular M rs ∧ ofList rs ≤ I ∧ d = rs.length} := by
  classical
  by_cases hIM : I • (⊤ : Submodule R M) = ⊤
  · rw [depth_eq_top_of_smul_top I M hIM]
    obtain ⟨r, hrI, hr⟩ :=
      Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I ⊤ Module.Finite.fg_top
        hIM.ge
    have hrreg : IsSMulRegular M r := by
      intro m m' h
      simpa only [hr _ Submodule.mem_top] using h
    have hrtop : r • (⊤ : Submodule R M) = ⊤ := by
      apply top_unique
      intro m hm
      exact (Submodule.mem_smul_pointwise_iff_exists m r ⊤).mpr ⟨m, hm, hr m hm⟩
    haveI : Subsingleton (QuotSMulTop r M) :=
      Submodule.Quotient.subsingleton_iff.mpr hrtop
    apply le_antisymm _ le_top
    apply ENat.forall_natCast_le_iff_le.mp
    intro n _
    have hweak : IsWeaklyRegular M (r :: List.replicate n 0) := by
      apply IsWeaklyRegular.cons hrreg
      exact ⟨fun _ _ => Function.injective_of_subsingleton _⟩
    have hmem : ofList (r :: List.replicate n 0) ≤ I := by
      apply span_le.mpr
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hrI
      · have hx0 : x = 0 := (List.mem_replicate.mp hx).2
        simpa [hx0] using I.zero_mem
    exact (show (n : ℕ∞) ≤ (r :: List.replicate n 0).length by simp).trans
      (le_sSup ⟨r :: List.replicate n 0, hweak, hmem, rfl⟩)
  · rw [depth_eq_sSup_lengths_of_smul_top_ne_top I M hIM]
    congr 1
    ext d
    constructor
    · rintro ⟨rs, hreg, hrs, hd⟩
      exact ⟨rs, hreg.toIsWeaklyRegular, hrs, hd⟩
    · rintro ⟨rs, hweak, hrs, hd⟩
      refine ⟨rs, ⟨hweak, ?_⟩, hrs, hd⟩
      intro heq
      apply hIM
      apply top_unique
      calc
        ⊤ = ofList rs • (⊤ : Submodule R M) := heq
        _ ≤ I • ⊤ := Submodule.smul_mono_left hrs

/-- A natural number is at most the depth precisely when the ideal generates
the whole module or contains a regular sequence of that length. -/
@[stacks 0AUI "regular-sequence length characterization"]
theorem natCast_le_depth_iff
    (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ) :
    (n : ℕ∞) ≤ I.regularSequenceDepth M ↔
      I • (⊤ : Submodule R M) = ⊤ ∨
        ∃ rs : List R, IsRegular M rs ∧ ofList rs ≤ I ∧ rs.length = n := by
  classical
  by_cases hIM : I • (⊤ : Submodule R M) = ⊤
  · simp [hIM]
  · rw [depth_eq_sSup_lengths_of_smul_top_ne_top I M hIM]
    haveI : Nontrivial (M ⧸ (I • (⊤ : Submodule R M))) :=
      Submodule.Quotient.nontrivial_iff.mpr hIM
    haveI : Nontrivial M := (Submodule.mkQ_surjective (I • (⊤ : Submodule R M))).nontrivial
    constructor
    · intro hn
      exact Or.inr (exists_regular_of_nat_le_sSup I n hn)
    · rintro (h | ⟨rs, hreg, hrs, hlen⟩)
      · exact (hIM h).elim
      · exact le_sSup ⟨rs, hreg, hrs, by rw [hlen]⟩

/-- For the regular self-module, the exceptional depth-infinity condition is
equivalent to the ideal being the unit ideal. -/
@[stacks 0AUI "self-module characterization"]
theorem natCast_le_depth_self_iff
    (I : Ideal R) (n : ℕ) :
    (n : ℕ∞) ≤ I.regularSequenceDepth R ↔
      I = ⊤ ∨ ∃ rs : List R,
        IsRegular R rs ∧ ofList rs ≤ I ∧ rs.length = n := by
  simpa using natCast_le_depth_iff I R n

end Ideal

namespace Ideal

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- For a proper ideal action on a finite Noetherian module, quotienting by a
regular element of the ideal lowers ideal depth by one. -/
@[stacks 0BUW]
theorem depth_quotSMulTop_eq_sub_one (I : Ideal A)
    (hIM : I • (⊤ : Submodule A M) ≠ ⊤) {x : A}
    (hx : x ∈ I) (hreg : IsSMulRegular M x) :
    I.regularSequenceDepth (QuotSMulTop x M) = I.regularSequenceDepth M - 1 := by
  apply le_antisymm (depth_quot_le_sub_one_for_regular I hIM hx hreg)
  haveI : Module.Finite A ((ModuleCat.of A M).smulShortComplex x).X₁ := by
    change Module.Finite A M
    infer_instance
  haveI : Module.Finite A ((ModuleCat.of A M).smulShortComplex x).X₂ := by
    change Module.Finite A M
    infer_instance
  haveI : Module.Finite A ((ModuleCat.of A M).smulShortComplex x).X₃ := by
    change Module.Finite A (QuotSMulTop x M)
    infer_instance
  have h : I.regularSequenceDepth (QuotSMulTop x M) ≥
      min (I.regularSequenceDepth M) (I.regularSequenceDepth M - 1) :=
    (hreg.smulShortComplex_shortExact (M := ModuleCat.of A M)).idealDepth_right_ge_min I
  simpa only [min_eq_right tsub_le_self] using h

/-- Every finite regular sequence contained in an ideal extends to a regular
sequence contained in that ideal whose length equals the ideal depth. -/
@[stacks 0BUW]
theorem exists_isRegular_append_eq_depth (I : Ideal A)
    (hIM : I • (⊤ : Submodule A M) ≠ ⊤) {rs : List A}
    (hreg : IsRegular M rs) (hrsI : Ideal.ofList rs ≤ I) :
    ∃ rs' : List A, IsRegular M (rs ++ rs') ∧
      Ideal.ofList (rs ++ rs') ≤ I ∧ I.regularSequenceDepth M = (rs ++ rs').length := by
  induction rs generalizing M with
  | nil =>
    haveI := hreg.nontrivial
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
      (ne_of_lt (depth_lt_top_of_smul_top_ne_top I hIM))
    obtain ⟨ys, hys, hysI, hlen⟩ := (natCast_le_depth_iff I M n).mp hn.le |>.resolve_left hIM
    exact ⟨ys, by simpa using hys, by simpa using hysI, by simpa [hlen] using hn.symm⟩
  | cons x xs ih =>
    have hxI : x ∈ I := hrsI (Ideal.subset_span (by simp))
    have hxsI : Ideal.ofList xs ≤ I := by
      rw [Ideal.ofList_cons] at hrsI
      exact le_trans le_sup_right hrsI
    obtain ⟨hxreg, hxs⟩ := (isRegular_cons_iff M x xs).mp hreg
    obtain ⟨ys, hys, hysI, hlen⟩ :=
      ih (ideal_smul_top_quot_ne_top_for_depth I hIM hxI) hxs hxsI
    have hpos : (1 : ℕ∞) ≤ I.regularSequenceDepth M :=
      (show (1 : ℕ∞) ≤ (x :: xs).length by simp).trans
        (length_le_depth_for_regular I hreg hrsI)
    refine ⟨ys, by simpa using IsRegular.cons hxreg hys, ?_, ?_⟩
    · simpa [Ideal.ofList_cons] using
        (sup_le ((Ideal.span_singleton_le_iff_mem I).mpr hxI) hysI)
    · calc
        I.regularSequenceDepth M = I.regularSequenceDepth (QuotSMulTop x M) + 1 := by
          rw [depth_quotSMulTop_eq_sub_one I hIM hxI hxreg, tsub_add_cancel_of_le hpos]
        _ = ((xs ++ ys).length : ℕ∞) + 1 := by rw [hlen]
        _ = ((x :: xs ++ ys).length : ℕ∞) := by simp

end Ideal
