module

public import Mathlib.Data.NNRat.Order
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import ReasLib.RingTheory.Valuation.RankOneAdic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.Topology.Adic.Hom

/-!
# Nonnegative rational-exponent series

The ring of series `∑ a_α t^α` with `α ∈ ℚ≥0` and only finitely many
nonzero coefficients of exponent `≤ n` for each `n : ℕ`, realized as a
subring of `HahnSeries ℚ≥0 κ`.
-/

@[expose] public section

noncomputable section

universe u

open HahnSeries IsLocalRing

/-- The ring of nonnegative rational-exponent series with coefficients in `κ`
whose support is finite on each initial interval `Set.Iic (n : ℚ≥0)`. -/
def RationalExponentSeries (κ : Type u) [CommRing κ] : Subring (HahnSeries ℚ≥0 κ) where
  carrier := {f | ∀ n : ℕ, (f.support ∩ Set.Iic (n : ℚ≥0)).Finite}
  add_mem' := by
    intro left right leftFinite rightFinite cutoff
    apply ((leftFinite cutoff).union (rightFinite cutoff)).subset
    intro exponent membership
    rcases HahnSeries.support_add_subset left right membership.1 with inLeft | inRight
    · exact Or.inl ⟨inLeft, membership.2⟩
    · exact Or.inr ⟨inRight, membership.2⟩
  zero_mem' := by
    intro cutoff
    simp
  mul_mem' := by
    intro left right leftFinite rightFinite cutoff
    apply ((leftFinite cutoff).image2 (· + ·) (rightFinite cutoff)).subset
    intro exponent membership
    rcases HahnSeries.support_mul_subset membership.1 with
      ⟨leftExponent, inLeft, rightExponent, inRight, rfl⟩
    exact Set.mem_image2.mpr ⟨leftExponent,
      ⟨inLeft, le_trans
        (le_add_of_nonneg_right (zero_le : (0 : ℚ≥0) ≤ rightExponent)) membership.2⟩,
      rightExponent,
      ⟨inRight, le_trans
        (le_add_of_nonneg_left (zero_le : (0 : ℚ≥0) ≤ leftExponent)) membership.2⟩,
      rfl⟩
  one_mem' := by
    intro cutoff
    exact (Set.finite_singleton (0 : ℚ≥0)).subset fun exponent membership =>
      HahnSeries.support_single_subset membership.1
  neg_mem' := by
    intro series seriesFinite cutoff
    exact (seriesFinite cutoff).subset fun exponent membership =>
      ⟨HahnSeries.support_neg_subset series membership.1, membership.2⟩

namespace RationalExponentSeries

/-- Membership in `RationalExponentSeries κ` is the bounded-support condition. -/
theorem mem_iff {κ : Type u} [CommRing κ] {f : HahnSeries ℚ≥0 κ} :
    f ∈ RationalExponentSeries κ ↔
      ∀ n : ℕ, (f.support ∩ Set.Iic (n : ℚ≥0)).Finite :=
  Iff.rfl

/-- The monomial of exponent one has finite support in every bounded interval. -/
theorem t_mem (κ : Type u) [CommRing κ] :
    HahnSeries.single (1 : ℚ≥0) 1 ∈ RationalExponentSeries κ := by
  intro cutoff
  exact (Set.finite_singleton (1 : ℚ≥0)).subset fun exponent membership =>
    HahnSeries.support_single_subset membership.1

/-- The monomial `t` of exponent `1`. -/
def t (κ : Type u) [CommRing κ] : RationalExponentSeries κ :=
  ⟨HahnSeries.single (1 : ℚ≥0) 1, t_mem κ⟩

/-- The monomial `t` is nonzero when the coefficient ring is a field. -/
theorem t_ne_zero (κ : Type u) [Field κ] : t κ ≠ 0 :=
  by
    intro h
    have h' : (HahnSeries.single (1 : ℚ≥0) (1 : κ) : HahnSeries ℚ≥0 κ) = 0 :=
      congrArg Subtype.val h
    exact HahnSeries.single_ne_zero (one_ne_zero : (1 : κ) ≠ 0) h'

/-- The `t`-adic topology on the rational-exponent series ring. -/
instance instTopologicalSpace (κ : Type u) [CommRing κ] :
    TopologicalSpace (RationalExponentSeries κ) :=
  (Ideal.span {t κ}).adicTopology

/-- The `t`-adic topology is a ring topology. -/
instance instIsTopologicalRing (κ : Type u) [CommRing κ] :
    IsTopologicalRing (RationalExponentSeries κ) :=
  (Ideal.nonarchimedean (Ideal.span {t κ})).toIsTopologicalRing

/-- The ambient topology on the series ring is the `t`-adic topology. -/
theorem isAdic_span_t (κ : Type u) [CommRing κ] :
    IsAdic (Ideal.span {t κ}) :=
  rfl

/-- The `t`-adic topology on the rational-exponent series ring is pre-adic. -/
instance instIsPreadicRing (κ : Type u) [CommRing κ] :
    TopologicalRing.IsPreadicRing (RationalExponentSeries κ) where
  exists_ideal_isAdic := ⟨Ideal.span {t κ}, isAdic_span_t κ⟩

/-- The rational-exponent series ring over a field is a domain. -/
instance instIsDomain (κ : Type u) [Field κ] : IsDomain (RationalExponentSeries κ) :=
  inferInstance

/-- The rational-exponent series ring over a field is a valuation ring. -/
instance instValuationRing (κ : Type u) [Field κ] : ValuationRing (RationalExponentSeries κ) :=
  sorry

/-- The valuative relation induced by the fraction-field valuation restricted to the series ring. -/
@[reducible]
def valuativeRel (κ : Type u) [Field κ] : ValuativeRel (RationalExponentSeries κ) :=
  ValuativeRel.ofValuation (ValuationRing.Adic.valuationRingComap (RationalExponentSeries κ))

/-- The series ring carries its canonical restricted-valuation relation. -/
instance instValuativeRel (κ : Type u) [Field κ] : ValuativeRel (RationalExponentSeries κ) :=
  valuativeRel κ

/-- Comparison in the series ring is comparison of its canonical restricted valuation. -/
theorem vle_iff (κ : Type u) [Field κ] (left right : RationalExponentSeries κ) :
    left ≤ᵥ right ↔
      ValuationRing.Adic.valuationRingComap (RationalExponentSeries κ) left ≤
        ValuationRing.Adic.valuationRingComap (RationalExponentSeries κ) right :=
  Iff.rfl

/-- The fraction-field valuation is compatible with the canonical series-ring relation. -/
instance instCompatible_valuationRing_comap (κ : Type u) [Field κ] :
    Valuation.Compatible (ValuationRing.Adic.valuationRingComap (RationalExponentSeries κ)) :=
  Valuation.Compatible.ofValuation _

/-- The rational-exponent series ring is `t`-adically complete. -/
instance instIsAdicComplete_span_t (κ : Type u) [Field κ] :
    IsAdicComplete (Ideal.span {t κ}) (RationalExponentSeries κ) :=
  sorry

/-- The monomial `t` lies in the maximal ideal. -/
theorem t_mem_maximalIdeal (κ : Type u) [Field κ] :
    t κ ∈ maximalIdeal (RationalExponentSeries κ) :=
  by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro ht
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp ht
    have hprod :
        ((HahnSeries.single (1 : ℚ≥0) (1 : κ) : HahnSeries ℚ≥0 κ) *
          (y : HahnSeries ℚ≥0 κ)).coeff 0 = 0 := by
      by_contra h
      have hmem : (0 : ℚ≥0) ∈
          (HahnSeries.single (1 : ℚ≥0) (1 : κ) *
            (y : HahnSeries ℚ≥0 κ)).support := h
      rcases HahnSeries.support_mul_subset hmem with ⟨a, ha, b, hb, hab⟩
      have ha' : a = (1 : ℚ≥0) := HahnSeries.eq_of_mem_support_single ha
      subst a
      have hne : (0 : ℚ≥0) ≠ 1 + b := by positivity
      exact hne hab.symm
    have hval := congrArg (fun z : RationalExponentSeries κ =>
      (z : HahnSeries ℚ≥0 κ).coeff 0) hy
    change ((HahnSeries.single (1 : ℚ≥0) (1 : κ) *
      (y : HahnSeries ℚ≥0 κ)).coeff 0) =
      (1 : HahnSeries ℚ≥0 κ).coeff 0 at hval
    rw [hprod] at hval
    simpa using hval

/-- The rational-exponent series ring is weakly admissible in its `t`-adic topology. -/
instance instIsWeaklyAdmissibleRing (κ : Type u) [Field κ] :
    TopologicalRing.IsWeaklyAdmissibleRing (RationalExponentSeries κ) :=
  by
    rw [TopologicalRing.isWeaklyAdmissibleRing_iff]
    letI : UniformSpace (RationalExponentSeries κ) :=
      IsTopologicalAddGroup.rightUniformSpace (RationalExponentSeries κ)
    letI : IsUniformAddGroup (RationalExponentSeries κ) :=
      isUniformAddGroup_of_addCommGroup
    have hcomp : CompleteSpace (RationalExponentSeries κ) ∧
        T2Space (RationalExponentSeries κ) :=
      (isAdic_span_t κ).isAdicComplete_iff.mp inferInstance
    exact ⟨hcomp.2, hcomp.1⟩

/-- Every positive integral root of the exponent-one monomial is again a series. -/
theorem exists_pow_eq_t (κ : Type u) [CommRing κ] (n : ℕ) (hn : n ≠ 0) :
    ∃ r : RationalExponentSeries κ, r ^ n = t κ := by
  let r : RationalExponentSeries κ :=
    ⟨HahnSeries.single ((n : ℚ≥0)⁻¹) 1, fun _ =>
      (Set.finite_singleton ((n : ℚ≥0)⁻¹)).subset fun _ h =>
        HahnSeries.support_single_subset h.1⟩
  refine ⟨r, Subtype.ext ?_⟩
  change HahnSeries.single ((n : ℚ≥0)⁻¹) (1 : κ) ^ n = HahnSeries.single 1 1
  rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast hn)]

/-- There is no adic ring map from the rational-exponent series ring to a
complete discrete valuation ring equipped with its maximal-adic topology. -/
theorem not_isAdicHom_completeDVR {κ R : Type u} [Field κ] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] [TopologicalSpace R]
    [TopologicalRing.IsPreadicRing R] (hR : IsAdic (maximalIdeal R))
    (φ : RationalExponentSeries κ →+* R) : ¬ φ.IsAdicHom := by
  rintro ⟨I, hI, hmap⟩
  have hInhds : (I : Set (RationalExponentSeries κ)) ∈
      nhds (0 : RationalExponentSeries κ) := hI.1.mem_nhds I.zero_mem
  obtain ⟨a, _, ha⟩ := (isAdic_span_t κ).hasBasis_nhds_zero.mem_iff.mp hInhds
  have hta : t κ ^ a ∈ I :=
    ha (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) a)
  have hm : (maximalIdeal R : Set R) ∈ nhds (0 : R) :=
    hR.hasBasis_nhds_zero.mem_iff.mpr ⟨1, trivial, by simp⟩
  obtain ⟨b, _, hb⟩ := hmap.hasBasis_nhds_zero.mem_iff.mp hm
  have ht : φ (t κ) ∈ maximalIdeal R := by
    apply (inferInstance : (maximalIdeal R).IsPrime).mem_of_pow_mem (a * b)
    rw [pow_mul, ← map_pow]
    exact hb (Ideal.pow_mem_pow (Ideal.mem_map_of_mem φ hta) b)
  have hzero : φ (t κ) = 0 := by
    apply IsHausdorff.haus' (I := maximalIdeal R)
    intro n
    obtain ⟨r, hr⟩ := exists_pow_eq_t κ (n + 1) (Nat.succ_ne_zero n)
    have hrm : φ r ∈ maximalIdeal R :=
      (inferInstance : (maximalIdeal R).IsPrime).mem_of_pow_mem (n + 1) (by
        simpa only [← map_pow, hr] using ht)
    have hpow : φ (t κ) ∈ maximalIdeal R ^ n := by
      rw [← hr, map_pow]
      exact Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow hrm (n + 1))
    simpa using (SModEq.zero.mpr hpow)
  have htnhds : (Ideal.span {t κ} : Set (RationalExponentSeries κ)) ∈
      nhds (0 : RationalExponentSeries κ) :=
    (isAdic_span_t κ).hasBasis_nhds_zero.mem_iff.mpr ⟨1, trivial, by simp⟩
  obtain ⟨c, hc⟩ := hI.2.1 _ htnhds
  have hcz : (Ideal.map φ I) ^ c = ⊥ := by
    apply le_antisymm ?_ bot_le
    rw [← Ideal.map_pow]
    calc
      Ideal.map φ (I ^ c) ≤ Ideal.map φ (Ideal.span {t κ}) := Ideal.map_mono hc
      _ = ⊥ := by rw [Ideal.map_span, Set.image_singleton, hzero]; simp
  have hz : ({0} : Set R) ∈ nhds (0 : R) :=
    hmap.hasBasis_nhds_zero.mem_iff.mpr ⟨c, trivial, by simp [hcz]⟩
  obtain ⟨n, _, hn⟩ := hR.hasBasis_nhds_zero.mem_iff.mp hz
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hpm : p ∈ maximalIdeal R := by
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hp.not_isUnit
  exact (pow_ne_zero n hp.ne_zero) (hn (Ideal.pow_mem_pow hpm n))

/-- A series in the maximal ideal has zero constant coefficient. -/
theorem coeff_zero_of_mem_maximalIdeal (κ : Type u) [Field κ]
    (f : RationalExponentSeries κ) (hf : f ∈ maximalIdeal (RationalExponentSeries κ)) :
    (f : HahnSeries ℚ≥0 κ).coeff 0 = 0 := by
  classical
  let ev : RationalExponentSeries κ →+* κ :=
    { toFun := fun f => (f : HahnSeries ℚ≥0 κ).coeff 0
      map_one' := HahnSeries.coeff_single_same 0 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := by
        intro left right
        change ((left : HahnSeries ℚ≥0 κ) * (right : HahnSeries ℚ≥0 κ)).coeff 0 =
          (left : HahnSeries ℚ≥0 κ).coeff 0 * (right : HahnSeries ℚ≥0 κ).coeff 0
        rw [HahnSeries.coeff_mul]
        apply Finset.sum_eq_single (0, 0)
        · intro ij hij hne
          have hz := (Finset.mem_antidiagonal.mp hij).2.2
          obtain ⟨hleft, hright⟩ := add_eq_zero.mp hz
          exact False.elim (hne (Prod.ext hleft hright))
        · intro habsent
          by_cases hl : (left : HahnSeries ℚ≥0 κ).coeff 0 = 0
          · simp [hl]
          by_cases hr : (right : HahnSeries ℚ≥0 κ).coeff 0 = 0
          · simp [hr]
          exact False.elim (habsent (Finset.mem_antidiagonal.mpr ⟨hl, hr, zero_add 0⟩)) }
  have hevsurj : Function.Surjective ev := by
    intro a
    refine ⟨⟨HahnSeries.single 0 a, fun _ =>
      (Set.finite_singleton 0).subset fun _ h => HahnSeries.support_single_subset h.1⟩, ?_⟩
    exact HahnSeries.coeff_single_same 0 a
  have hker := IsLocalRing.ker_eq_maximalIdeal ev hevsurj
  exact (show f ∈ RingHom.ker ev from hker.symm ▸ hf)

/-- Removing an initial zero interval amounts to division by the monomial `t`. -/
theorem exists_t_mul_eq_of_coeff_eq_zero (κ : Type u) [CommRing κ]
    (f : RationalExponentSeries κ)
    (hf : ∀ q : ℚ≥0, q < 1 → (f : HahnSeries ℚ≥0 κ).coeff q = 0) :
    ∃ g : RationalExponentSeries κ, t κ * g = f := by
  let c : ℚ≥0 → κ := fun q => (f : HahnSeries ℚ≥0 κ).coeff (q + 1)
  have hfinite : ∀ n : ℕ, (Function.support c ∩ Set.Iic (n : ℚ≥0)).Finite := by
    intro n
    apply ((f.property (n + 1)).image (fun q : ℚ≥0 => q - 1)).subset
    intro q hq
    refine ⟨q + 1, ⟨hq.1, ?_⟩, by simp⟩
    change q + 1 ≤ ((n + 1 : ℕ) : ℚ≥0)
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_right hq.2 (1 : ℚ≥0)
  have hpwo : (Function.support c).IsPWO := by
    apply Set.IsWF.isPWO
    rw [Set.isWF_iff_no_descending_seq]
    intro a ha hmem
    obtain ⟨n, hn⟩ := exists_nat_gt (a 0)
    have hfin : (Set.range a).Finite :=
      (hfinite n).subset (by
        rintro q ⟨m, rfl⟩
        exact ⟨hmem m, (ha.antitone (Nat.zero_le m)).trans hn.le⟩)
    exact Set.infinite_range_of_injective ha.injective hfin
  let g : RationalExponentSeries κ := ⟨⟨c, hpwo⟩, hfinite⟩
  refine ⟨g, Subtype.ext ?_⟩
  apply HahnSeries.ext
  funext q
  change (HahnSeries.single 1 (1 : κ) * (g : HahnSeries ℚ≥0 κ)).coeff q =
    (f : HahnSeries ℚ≥0 κ).coeff q
  by_cases hq : 1 ≤ q
  · obtain ⟨a, rfl⟩ := exists_add_of_le hq
    rw [add_comm (1 : ℚ≥0) a, HahnSeries.coeff_single_mul_add, one_mul]
  · rw [hf q (lt_of_not_ge hq)]
    by_contra h
    have hmem : q ∈ (HahnSeries.single 1 (1 : κ) * (g : HahnSeries ℚ≥0 κ)).support := h
    obtain ⟨a, ha, b, hb, hab⟩ := HahnSeries.support_mul_subset hmem
    have ha' : a = (1 : ℚ≥0) := HahnSeries.eq_of_mem_support_single ha
    exact hq (hab ▸ (ha' ▸ le_add_of_nonneg_right (zero_le : (0 : ℚ≥0) ≤ b)))

/-- The radical of the ideal generated by `t` is the maximal ideal of the
rational-exponent series ring over a field. -/
theorem radical_span_t_eq_maximalIdeal (κ : Type u) [Field κ] :
    (Ideal.span {t κ}).radical = maximalIdeal (RationalExponentSeries κ) := by
  apply le_antisymm
  · rintro f ⟨n, hn⟩
    apply (inferInstance : (maximalIdeal (RationalExponentSeries κ)).IsPrime).mem_of_pow_mem n
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (t_mem_maximalIdeal κ))) hn
  · intro f hf
    by_cases hz : f = 0
    · subst f
      exact Ideal.zero_mem _
    have hfne : (f : HahnSeries ℚ≥0 κ) ≠ 0 := fun h => hz (Subtype.ext h)
    have hc0 := coeff_zero_of_mem_maximalIdeal κ f hf
    have hpos : 0 < (f : HahnSeries ℚ≥0 κ).order := by
      apply lt_of_le_of_ne (zero_le : (0 : ℚ≥0) ≤ (f : HahnSeries ℚ≥0 κ).order)
      intro h
      apply (HahnSeries.coeff_order_eq_zero.not.mpr hfne)
      rw [← h]
      exact hc0
    obtain ⟨n, hn⟩ := exists_nat_gt ((f : HahnSeries ℚ≥0 κ).order)⁻¹
    have hge : 1 ≤ ((f ^ n : RationalExponentSeries κ) : HahnSeries ℚ≥0 κ).order := by
      change 1 ≤ ((f : HahnSeries ℚ≥0 κ) ^ n).order
      rw [HahnSeries.order_pow, nsmul_eq_mul]
      calc
        1 = ((f : HahnSeries ℚ≥0 κ).order)⁻¹ * (f : HahnSeries ℚ≥0 κ).order :=
          (inv_mul_cancel₀ (ne_of_gt hpos)).symm
        _ ≤ (n : ℚ≥0) * (f : HahnSeries ℚ≥0 κ).order :=
          mul_le_mul_of_nonneg_right hn.le (zero_le : (0 : ℚ≥0) ≤ (f : HahnSeries ℚ≥0 κ).order)
    obtain ⟨g, hg⟩ := exists_t_mul_eq_of_coeff_eq_zero κ (f ^ n)
      (fun q hq => HahnSeries.coeff_eq_zero_of_lt_order (hq.trans_le hge))
    exact ⟨n, Ideal.mem_span_singleton.mpr ⟨g, hg.symm⟩⟩

/-- The monomial `t` is nonzero and belongs to the non-finitely-generated maximal
ideal of the rational-exponent series ring over a field. -/
theorem «example» (κ : Type u) [Field κ] :
    t κ ∈ maximalIdeal (RationalExponentSeries κ) ∧
      t κ ≠ 0 ∧ ¬ (maximalIdeal (RationalExponentSeries κ)).FG :=
  by
    refine ⟨t_mem_maximalIdeal κ, t_ne_zero κ, ?_⟩
    intro hFG
    have hFG' : (Ideal.span {t κ}).radical.FG := by
      rwa [radical_span_t_eq_maximalIdeal κ]
    obtain ⟨n, hn⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span {t κ}) hFG'
    rw [radical_span_t_eq_maximalIdeal κ] at hn
    obtain ⟨r, hr⟩ := exists_pow_eq_t κ (n + 1) (Nat.succ_ne_zero n)
    have hrm : r ∈ maximalIdeal (RationalExponentSeries κ) :=
      (inferInstance : (maximalIdeal (RationalExponentSeries κ)).IsPrime).mem_of_pow_mem
        (n + 1) (hr.symm ▸ t_mem_maximalIdeal κ)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hn (Ideal.pow_mem_pow hrm n))
    have hroot := congrArg (fun z : RationalExponentSeries κ =>
      (z : HahnSeries ℚ≥0 κ).order) hr
    change ((r : HahnSeries ℚ≥0 κ) ^ (n + 1)).order =
      (HahnSeries.single 1 (1 : κ)).order at hroot
    rw [HahnSeries.order_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul] at hroot
    have hpos : 0 < (r : HahnSeries ℚ≥0 κ).order := by
      by_contra! h
      have hz := le_antisymm h (zero_le : (0 : ℚ≥0) ≤ (r : HahnSeries ℚ≥0 κ).order)
      simp [hz] at hroot
    have hrne : (r : HahnSeries ℚ≥0 κ) ≠ 0 := by
      intro h
      simpa [h] using hpos
    have hprod : (t κ : HahnSeries ℚ≥0 κ) * (s : HahnSeries ℚ≥0 κ) ≠ 0 := by
      change ((t κ * s : RationalExponentSeries κ) : HahnSeries ℚ≥0 κ) ≠ 0
      rw [← hs]
      exact pow_ne_zero n hrne
    have hord := congrArg (fun z : RationalExponentSeries κ =>
      (z : HahnSeries ℚ≥0 κ).order) hs
    change ((r : HahnSeries ℚ≥0 κ) ^ n).order =
      (HahnSeries.single 1 (1 : κ) * (s : HahnSeries ℚ≥0 κ)).order at hord
    rw [HahnSeries.order_pow, HahnSeries.order_mul
      (HahnSeries.single_ne_zero one_ne_zero) (mul_ne_zero_iff.mp hprod).2,
      HahnSeries.order_single one_ne_zero, nsmul_eq_mul] at hord
    have hbound : 1 ≤ (n : ℚ≥0) * (r : HahnSeries ℚ≥0 κ).order := by
      rw [hord]
      exact le_add_of_nonneg_right (zero_le : (0 : ℚ≥0) ≤ (s : HahnSeries ℚ≥0 κ).order)
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hroot
    have hlt : (1 : ℚ≥0) < 1 := calc
      1 ≤ (n : ℚ≥0) * (r : HahnSeries ℚ≥0 κ).order := hbound
      _ < (n : ℚ≥0) * (r : HahnSeries ℚ≥0 κ).order +
          (r : HahnSeries ℚ≥0 κ).order := lt_add_of_pos_right _ hpos
      _ = 1 := hroot
    exact (lt_irrefl 1) hlt

/-- The canonical valuative relation on the rational-exponent series ring has rank at most one. -/
instance instIsRankLeOne (κ : Type u) [Field κ] :
    ValuativeRel.IsRankLeOne (RationalExponentSeries κ) :=
  by
    obtain ⟨emb, hemb⟩ := ValuationRing.Adic.exists_strictMono_emb_of_completePrincipal
      (R := RationalExponentSeries κ) (J := Ideal.span {t κ})
      (h_prin := by exact ⟨t κ, by simp⟩)
      (h_adic := isAdic_span_t κ)
      (h_rad := radical_span_t_eq_maximalIdeal κ)
    exact ⟨⟨emb, hemb⟩⟩

end RationalExponentSeries
