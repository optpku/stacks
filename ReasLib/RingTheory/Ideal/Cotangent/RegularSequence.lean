module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Tactic.Ring
public import ReasLib.RingTheory.CohenMacaulay.RegularSequence
public import ReasLib.RingTheory.Ideal.Cotangent.Generation

@[expose] public section

/-!
# Cotangent Generators and Regular Sequences

@stack 00SC

This leaf combines the ideal-theoretic cotangent-generation bridge with the
local Cohen--Macaulay expected-codimension criterion.
-/

universe u

namespace Ideal.Cotangent

variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- Nakayama for the canonical quotient map `I → I/I²`, with only finite
 generation of the ideal and containment in the Jacobson radical. -/
theorem map_toCotangent_eq_top_iff
    {I : Ideal R} [Module.Finite R I]
    (hI : I ≤ Ring.jacobson R) (N : Submodule R I) :
    N.map I.toCotangent = ⊤ ↔ N = ⊤ := by
  constructor
  · intro hN
    apply top_unique
    apply (Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype I) _ _).mp
    rw [Submodule.map_top, Submodule.range_subtype]
    apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (Module.Finite.iff_fg.mp ‹Module.Finite R I›)
      (by simpa only [Ideal.jacobson_bot] using hI)
    rw [Ideal.smul_eq_mul, ← pow_two, ← Ideal.map_toCotangent_ker,
      ← Submodule.map_sup, ← Submodule.comap_map_eq, hN,
      Submodule.comap_top, Submodule.map_top, Submodule.range_subtype]
  · rintro rfl
    simpa only [Submodule.map_top] using I.toCotangent_range

/-- The specified ideal generators and their specified cotangent classes
 generate simultaneously; no choice of a different family is involved. -/
theorem span_range_toCotangent_eq_top_iff
    {I : Ideal R} [Module.Finite R I] (hI : I ≤ Ring.jacobson R)
    {ι : Type*} (xs : ι → I) :
    Submodule.span (R ⧸ I) (Set.range fun i ↦ I.toCotangent (xs i)) = ⊤ ↔
      Ideal.span (Set.range fun i ↦ (xs i : R)) = I := by
  rw [← (Submodule.restrictScalars_injective R (R ⧸ I) I.Cotangent).eq_iff,
    Submodule.restrictScalars_span R (R ⧸ I) Ideal.Quotient.mk_surjective]
  change Submodule.span R (Set.range fun i ↦ I.toCotangent (xs i)) = ⊤ ↔ _
  change Submodule.span R (Set.range (I.toCotangent ∘ xs)) = ⊤ ↔ _
  rw [Set.range_comp, ← Submodule.map_span,
    map_toCotangent_eq_top_iff hI,
    ← (Submodule.map_injective_of_injective (Submodule.injective_subtype I)).eq_iff,
    Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
  simp only [← Set.range_comp]
  rfl

/-- A relation on a weakly regular finite sequence has all its coefficients
in the generated ideal.  The proof successively removes the final entry. -/
theorem coeff_mem_span_of_isWeaklyRegular {n : ℕ} {f : Fin n → R}
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn f))
    (a : Fin n → R) (ha : ∑ i, a i * f i = 0) :
    ∀ i, a i ∈ Ideal.span (Set.range f) := by
  classical
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    let g : Fin n → R := fun i ↦ f i.castSucc
    let J := Ideal.span (Set.range g)
    let I := Ideal.span (Set.range f)
    have hlist : Ideal.ofList (List.ofFn g) = J := by
      simp only [Ideal.ofList, List.mem_ofFn]
      rfl
    have hprefix : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn g) := by
      apply ((RingTheory.Sequence.isWeaklyRegular_append_iff R
        (List.ofFn g) [f (Fin.last n)]).mp ?_).1
      simpa only [List.ofFn_succ', List.concat_eq_append, g] using hreg
    have htake : (List.ofFn f).take n = List.ofFn g := by
      rw [List.ofFn_succ', List.concat_eq_append, List.take_append_of_le_length (by simp)]
      simp [g]
    have hlast : IsSMulRegular (R ⧸ J) (f (Fin.last n)) := by
      have h := hreg.regular_mod_prev n (by simp)
      simp only [List.getElem_ofFn] at h
      change IsSMulRegular
        (R ⧸ (Ideal.ofList ((List.ofFn f).take n) • (⊤ : Ideal R))) (f (Fin.last n)) at h
      have heq : Ideal.ofList ((List.ofFn f).take n) • (⊤ : Ideal R) = J := by
        rw [htake, hlist, Ideal.smul_eq_mul, Ideal.mul_top]
      exact heq ▸ h
    have hzero : f (Fin.last n) • Ideal.Quotient.mk J (a (Fin.last n)) = 0 := by
      have h := congrArg (Ideal.Quotient.mk J) ha
      rw [Fin.sum_univ_castSucc] at h
      have hg (i : Fin n) : Ideal.Quotient.mk J (f i.castSucc) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
      simpa only [map_add, map_sum, map_mul, hg, mul_zero, Finset.sum_const_zero,
        zero_add, zero_mul, map_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm] using h
    have haJ : a (Fin.last n) ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp (hlast.right_eq_zero_of_smul hzero)
    obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp haJ
    have hrel : ∑ i : Fin n, (a i.castSucc + b i * f (Fin.last n)) * g i = 0 := by
      calc
        _ = (∑ i : Fin n, a i.castSucc * f i.castSucc) +
            (∑ i : Fin n, b i * g i) * f (Fin.last n) := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, g]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by rw [hb]; simpa only [Fin.sum_univ_castSucc] using ha
    have hcoeff := ih hprefix (fun i ↦ a i.castSucc + b i * f (Fin.last n)) hrel
    have hJI : J ≤ I := Ideal.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, rfl⟩)
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact hJI haJ
    · have hmul : b j * f (Fin.last n) ∈ I :=
        I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self _))
      simpa only [add_sub_cancel_right] using I.sub_mem (hJI (hcoeff j)) hmul

/-- The cotangent classes of specified regular generators are linearly independent. -/
theorem linearIndependent_toCotangent_of_isRegular_of_span_eq
    {I : Ideal R} {c : ℕ} (xs : Fin c → I)
    (hreg : RingTheory.Sequence.IsRegular R (List.ofFn fun i ↦ (xs i : R)))
    (hxs : Ideal.span (Set.range fun i ↦ (xs i : R)) = I) :
    LinearIndependent (R ⧸ I) (fun i ↦ I.toCotangent (xs i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hlift : ∀ j, ∃ r : R, Ideal.Quotient.mk I r = a j :=
    fun j ↦ Ideal.Quotient.mk_surjective (a j)
  choose r hr using hlift
  have hsum : ∑ j, r j • xs j ∈ LinearMap.ker I.toCotangent := by
    rw [LinearMap.mem_ker, map_sum]
    simpa only [map_smul, ← Ideal.Quotient.algebraMap_eq, ← hr, algebraMap_smul] using ha
  have hsquare : (∑ j, r j * (xs j : R)) ∈ I * I := by
    simpa only [pow_two, Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_mul]
      using I.mem_toCotangent_ker.mp hsum
  have hsquare' : (∑ j, r j * (xs j : R)) ∈
      I • Submodule.span R (Set.range fun j ↦ (xs j : R)) := by
    simpa only [hxs, Ideal.smul_eq_mul] using hsquare
  obtain ⟨b, hb, heq⟩ :=
    (Submodule.mem_ideal_smul_span_iff_exists_sum I
      (fun j ↦ (xs j : R)) _).mp hsquare'
  have heq' : ∑ j, b j * (xs j : R) = ∑ j, r j * (xs j : R) := by
    rw [Finsupp.sum_fintype] at heq
    · simpa only [smul_eq_mul] using heq
    · intro j
      exact zero_smul R _
  have hrel : ∑ j, (r j - b j) * (xs j : R) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, heq', sub_self]
  have hmem : r i - b i ∈ I := by
    rw [← hxs]
    exact coeff_mem_span_of_isWeaklyRegular hreg.toIsWeaklyRegular _ hrel i
  rw [← hr i, Ideal.Quotient.eq_zero_iff_mem]
  exact (I.sub_mem_iff_left (hb i)).mp hmem

/-- A regular sequence indexed by `Fin c` which generates an ideal gives a basis of the
cotangent module `I / I²` represented by the images of its chosen generators. -/
@[stacks 00SC "regular generators give a cotangent basis"]
theorem exists_basis_of_isRegular_of_span_eq
    {I : Ideal R} {c : ℕ} (xs : Fin c → I)
    (hreg : RingTheory.Sequence.IsRegular R (List.ofFn fun i => (xs i : R)))
    (hxs : Ideal.span (Set.range fun i => (xs i : R)) = I) :
    ∃ b : Module.Basis (Fin c) (R ⧸ I) I.Cotangent,
      ∀ i, b i = I.toCotangent (xs i) := by
  have hlin := linearIndependent_toCotangent_of_isRegular_of_span_eq xs hreg hxs
  have hspan : Submodule.span (R ⧸ I) (Set.range fun i ↦ I.toCotangent (xs i)) = ⊤ := by
    have hgen : Submodule.span R (Set.range xs) = ⊤ := by
      apply (Submodule.map_injective_of_injective (Submodule.injective_subtype I)).eq_iff.mp
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
      rw [← Set.range_comp]
      change Ideal.span (Set.range fun i ↦ (xs i : R)) = I
      exact hxs
    apply (Submodule.restrictScalars_injective R (R ⧸ I) I.Cotangent).eq_iff.mp
    rw [Submodule.restrictScalars_span R (R ⧸ I) Ideal.Quotient.mk_surjective]
    change Submodule.span R (Set.range fun i ↦ I.toCotangent (xs i)) = ⊤
    change Submodule.span R (Set.range (I.toCotangent ∘ xs)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hgen, Submodule.map_top,
      I.toCotangent_range]
  exact ⟨Module.Basis.mk hlin hspan.ge, Module.Basis.mk_apply _ _⟩

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable [Module.CohenMacaulay R R]

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 10.135.4 (Stacks tag `00SC`), corrected terminal assertion: if `c` specified
elements of a local ideal generate `I / I²` and the quotient has codimension `c`, then those
elements form a regular sequence.

The family is indexed by `Fin c` so the codimension and sequence length agree definitionally. -/
@[stacks 00SC "cotangent generators form a regular sequence"]
theorem isRegular_of_span_toCotangent_eq_top
    {I : Ideal R} {c : ℕ} (xs : Fin c → I)
    (hI : I ≤ IsLocalRing.maximalIdeal R)
    (hxs : Submodule.span (R ⧸ I) (Set.range fun i => I.toCotangent (xs i)) = ⊤)
    (hdim : ringKrullDim (R ⧸ I) + c = ringKrullDim R) :
    RingTheory.Sequence.IsRegular R (List.ofFn fun i => (xs i : R)) := by
  have hspan : Ideal.span (Set.range fun i ↦ (xs i : R)) = I :=
    (span_range_toCotangent_eq_top_iff
      (hI.trans (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge) xs).mp hxs
  have hlist : Ideal.ofList (List.ofFn fun i ↦ (xs i : R)) = I := by
    have hset : {x | x ∈ List.ofFn fun i ↦ (xs i : R)} =
        Set.range (fun i ↦ (xs i : R)) := by
      ext x
      exact List.mem_ofFn
    simpa only [Ideal.ofList, hset] using hspan
  apply (Module.CohenMacaulay.isRegular_iff_ringKrullDim_quotient_add_length_eq
    (xs := List.ofFn fun i ↦ (xs i : R)) ?_).mpr
  · exact (congrArg (fun J : Ideal R ↦ ringKrullDim (R ⧸ J) +
      (List.ofFn fun i ↦ (xs i : R)).length) hlist).trans
        (by simpa only [List.length_ofFn] using hdim)
  · intro x hx
    exact hI (by rw [← hlist]; exact Ideal.subset_span hx)

end Ideal.Cotangent
