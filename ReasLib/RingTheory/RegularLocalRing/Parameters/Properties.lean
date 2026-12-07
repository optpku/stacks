module

public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.RingTheory.Regular.RegularSequence
public import ReasLib.RingTheory.RegularLocalRing.Parameters.Dimension

@[expose] public section

/-!
# Derived Properties of Systems of Parameters

This module collects regular-sequence and quotient-regularity consequences of the chosen-family
parameter API.  The definitions themselves remain in `Parameters` so clients that only construct
parameter families do not import the regular-sequence development.
-/

universe u

namespace IsLocalRing

namespace IsRegularSystemOfParameters

/-- A Noetherian local ring admitting a regular system of parameters is a
regular local ring. -/
@[stacks 00NQ]
theorem isRegularLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {d : ℕ} {x : Fin d → maximalIdeal R}
    (hx : IsRegularSystemOfParameters x) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hx.1.2.1, ← hx.2]
  exact_mod_cast parameterIdeal_spanFinrank_le x

/-- Lemma 10.106.3 (1) (Tag 00NQ): the ordered family underlying a regular system of parameters
is a regular sequence. -/
@[stacks 00NQ]
theorem isRegular
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {d : ℕ} {x : Fin d → maximalIdeal R}
    (hx : IsRegularSystemOfParameters x) :
    RingTheory.Sequence.IsRegular R (List.ofFn fun i ↦ (x i : R)) := sorry

/-- Lemma 10.106.3 (2) (Tag 00NQ): quotienting a regular local ring by the parameter ideal of
any initial segment of a regular system of parameters again gives a regular local ring. -/
@[stacks 00NQ]
theorem isRegularLocalRing_quotient_parameterIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d i : ℕ}
    {x : Fin d → maximalIdeal R} (hx : IsRegularSystemOfParameters x) (hi : i ≤ d) :
    IsRegularLocalRing (R ⧸ parameterIdeal (x ∘ Fin.castLE hi)) := by
  classical
  let J := parameterIdeal (x ∘ Fin.castLE hi)
  have hJ : J ≤ maximalIdeal R := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact (x (Fin.castLE hi j)).2)
  letI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hJ)
  letI : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let z : Fin (d - i) → R ⧸ J := fun j ↦
    Ideal.Quotient.mk J (x ⟨i + j.val, by omega⟩)
  have hz : Ideal.span (Set.range z) = maximalIdeal (R ⧸ J) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective, ← hx.2, parameterIdeal, Ideal.map_span,
      ← Set.range_comp]
    apply le_antisymm
    · apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨i + j.val, by omega⟩, rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val < i
      · have heq : Ideal.Quotient.mk J (x j) = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          exact Ideal.subset_span ⟨⟨j.val, hj⟩, rfl⟩
        change Ideal.Quotient.mk J (x j) ∈ _
        rw [heq]
        exact Ideal.zero_mem _
      · apply Ideal.subset_span
        refine ⟨⟨j.val - i, by omega⟩, ?_⟩
        have hidx : (⟨i + (j.val - i), by omega⟩ : Fin d) = j := by
          apply Fin.ext
          dsimp
          omega
        change Ideal.Quotient.mk J (x ⟨i + (j.val - i), _⟩) =
          Ideal.Quotient.mk J (x j)
        rw [hidx]
  have hbound : (maximalIdeal (R ⧸ J)).spanFinrank ≤ d - i := by
    rw [← hz]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans
      (by simpa only [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin] using (Set.ncard_image_le (s := Set.univ) (f := z)))
  have hlow : (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J) + i := by
    rw [← hx.1.2.1]
    apply (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J
      (by simpa only [ringJacobson_eq_maximalIdeal] using hJ)).trans
    have hcast : (J.spanFinrank : WithBot ℕ∞) ≤ (i : WithBot ℕ∞) := by
      exact_mod_cast (parameterIdeal_spanFinrank_le (x ∘ Fin.castLE hi))
    exact add_le_add le_rfl hcast
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  apply (show ((maximalIdeal (R ⧸ J)).spanFinrank : WithBot ℕ∞) ≤ ((d - i : ℕ) : WithBot ℕ∞) from
    by exact_mod_cast hbound).trans
  apply (ENat.WithBot.add_le_add_natCast_right_iff (c := i)).mp
  simpa only [← Nat.cast_add, Nat.sub_add_cancel hi] using hlow

end IsRegularSystemOfParameters

namespace IsPartOfRegularSystemOfParameters

/-- Lemma 10.106.3 (Tag 00NQ), derived partial-system form: a partial regular system is a regular
sequence because it is the prefix of the complete `Fin d`-indexed extension supplied by
`IsPartOfRegularSystemOfParameters`. -/
theorem isRegular
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {d c : ℕ} {x : Fin c → maximalIdeal R}
    (hx : IsPartOfRegularSystemOfParameters d x) :
    RingTheory.Sequence.IsRegular R (List.ofFn fun i ↦ (x i : R)) := by
  obtain ⟨hcd, y, hxy, hy⟩ := hx
  have hprefix : (List.ofFn fun i ↦ (y i : R)).take c =
      List.ofFn (fun i ↦ (x i : R)) := by
    rw [← Fin.ofFn_take_eq_take_ofFn hcd]
    congr 1
    funext i
    exact congrArg Subtype.val (hxy i)
  apply RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R
    (fun r hr ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact (x i).2)
  rw [← hprefix]
  exact ((RingTheory.Sequence.isWeaklyRegular_append_iff R _
    ((List.ofFn fun i ↦ (y i : R)).drop c)).mp
    (by simpa only [List.take_append_drop] using hy.isRegular.toIsWeaklyRegular)).1


/-- Lemma 10.106.3 (Tag 00NQ), derived partial-system form: quotienting by the parameter ideal of
a partial regular system gives a regular local ring.  The partial family is the `Fin.castLE`
prefix of its witnessed complete extension. -/
theorem isRegularLocalRing_quotient_parameterIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d c : ℕ}
    {x : Fin c → maximalIdeal R} (hx : IsPartOfRegularSystemOfParameters d x) :
    IsRegularLocalRing (R ⧸ parameterIdeal x) := by
  obtain ⟨hcd, y, hxy, hy⟩ := hx
  have heq : y ∘ Fin.castLE hcd = x := funext hxy
  rw [← heq]
  exact hy.isRegularLocalRing_quotient_parameterIdeal hcd

end IsPartOfRegularSystemOfParameters

end IsLocalRing

namespace IsRegularLocalRing

/-- Tag 00NR: if a quotient of a regular local ring is regular local, then its kernel ideal is
the parameter ideal of a partial regular system of parameters. -/
@[stacks 00NR]
theorem exists_parameterIdeal_eq_of_quotient
    {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (I : Ideal R) (hI : IsRegularLocalRing (R ⧸ I)) :
    ∃ (c : ℕ) (x : Fin c → IsLocalRing.maximalIdeal R),
      IsLocalRing.IsPartOfRegularSystemOfParameters
          (IsLocalRing.maximalIdeal R).spanFinrank x ∧
        IsLocalRing.parameterIdeal x = I := sorry

/-- A quotient of a regular local ring is regular local exactly when its defining ideal is the
parameter ideal of a partial regular system of parameters. -/
@[stacks 00NR "quotient characterization"]
theorem quotient_iff_exists_parameterIdeal
    {R : Type u} [CommRing R] [IsRegularLocalRing R] (I : Ideal R) :
    IsRegularLocalRing (R ⧸ I) ↔
      ∃ (c : ℕ) (x : Fin c → IsLocalRing.maximalIdeal R),
        IsLocalRing.IsPartOfRegularSystemOfParameters
            (IsLocalRing.maximalIdeal R).spanFinrank x ∧
          IsLocalRing.parameterIdeal x = I := by
  constructor
  · exact exists_parameterIdeal_eq_of_quotient I
  · rintro ⟨c, x, hx, rfl⟩
    exact hx.isRegularLocalRing_quotient_parameterIdeal

end IsRegularLocalRing

universe v

namespace RingHom

/-- The kernel of a surjection between regular local rings is the parameter ideal of a partial
regular system of parameters in the source. -/
@[stacks 00NR "surjective kernel"]
theorem exists_parameterIdeal_eq_ker_of_surjective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    ∃ (c : ℕ) (x : Fin c → IsLocalRing.maximalIdeal R),
      IsLocalRing.IsPartOfRegularSystemOfParameters
          (IsLocalRing.maximalIdeal R).spanFinrank x ∧
        IsLocalRing.parameterIdeal x = RingHom.ker f := sorry

end RingHom
