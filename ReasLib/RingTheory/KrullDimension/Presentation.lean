module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Polynomial

@[expose] public section

/-!
# Krull Dimension Bounds from Finite Presentations

The statements in this leaf concern a chosen finite presentation over a
field.  They are independent of complete-intersection predicates and can be
reused whenever a presentation supplies generators and relations.

@stack 00ST
-/

universe u v w t

namespace MvPolynomial

variable {k : Type u} {ι : Type w} {σ : Type t} [Field k]

private theorem maximal_height_eq_card [Finite ι]
    (m : Ideal (MvPolynomial ι k)) [m.IsMaximal] : m.height = Nat.card ι := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let e' := (MvPolynomial.renameEquiv k e.symm).toRingEquiv
    let m' := m.map e'.toRingHom
    haveI : m'.IsMaximal := Ideal.map_isMaximal_of_equiv e'
    calc
      m.height = m'.height := (e'.height_map m).symm
      _ = Nat.card _ := ih m'
      _ = Nat.card _ := by rw [Nat.card_congr e]
  | h_empty =>
    have h : (m.height : WithBot ℕ∞) ≤ 0 := by
      simpa using Ideal.height_le_ringKrullDim_of_ne_top (I := m) Ideal.IsPrime.ne_top'
    have h' : m.height ≤ 0 := by exact_mod_cast h
    simpa using h'.antisymm bot_le
  | @h_option α _ ih =>
    let e := (MvPolynomial.optionEquivLeft k α).toRingEquiv
    let m' := m.map e.toRingHom
    haveI : m'.IsMaximal := Ideal.map_isMaximal_of_equiv e
    haveI : (m'.under (MvPolynomial α k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing m'
    calc
      m.height = m'.height := (e.height_map m).symm
      _ = (m'.under (MvPolynomial α k)).height + 1 :=
        Polynomial.height_eq_height_add_one (m'.under _) m'
      _ = Nat.card (Option α) := by rw [ih]; simp [Nat.card_eq_fintype_card, Nat.cast_add]

/-- A nonempty quotient of affine space over a field satisfies the
Krull-height lower bound determined by its variables and defining relations.
The nonempty-spectrum hypothesis is necessary because the zero quotient has
Krull dimension `⊥`. -/
@[stacks 00ST "polynomial quotient Krull-height lower bound"]
theorem card_vars_le_ringKrullDim_quotient_add_card_relations
    [Finite ι] [Finite σ] (f : σ → MvPolynomial ι k)
    (hQ : Nonempty (PrimeSpectrum (MvPolynomial ι k ⧸ Ideal.span (Set.range f)))) :
    (Nat.card ι : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial ι k ⧸ Ideal.span (Set.range f)) + Nat.card σ := by
  classical
  let I := Ideal.span (Set.range f)
  obtain ⟨q⟩ := hQ
  have hle : I ≤ (PrimeSpectrum.comap (Ideal.Quotient.mk I) q).asIdeal := by
    change I ≤ Ideal.comap (Ideal.Quotient.mk I) q.asIdeal
    simpa only [Ideal.mk_ker] using
      (Ideal.ker_le_comap (K := q.asIdeal) (Ideal.Quotient.mk I))
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top
    (PrimeSpectrum.comap (Ideal.Quotient.mk I) q).isPrime.ne_top hle
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  letI := hm
  have h := Ideal.height_le_ringKrullDim_quotient_add_encard
    (p := m) (Set.range f) (Ideal.span_le.mp hIm)
  rw [maximal_height_eq_card m] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact_mod_cast (show (Set.range f).encard ≤ (Nat.card σ : ℕ∞) from by
    letI := Fintype.ofFinite σ
    simpa [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card] using
      Set.encard_image_le f (Set.univ : Set σ))

end MvPolynomial

namespace Algebra.Presentation

variable {k : Type u} {S : Type v} {ι : Type w} {σ : Type t}
variable [Field k] [CommRing S] [Algebra k S]

/-- A nonempty algebra with a finite presentation over a field satisfies the
Krull-height lower bound determined by its generators and relations. -/
@[stacks 00ST "finite presentation Krull-height lower bound"]
theorem card_generators_le_ringKrullDim_add_card_relations
    [Finite ι] [Finite σ] (P : Presentation k S ι σ)
    (hS : Nonempty (PrimeSpectrum S)) :
    (Nat.card ι : WithBot ℕ∞) ≤ ringKrullDim S + Nat.card σ := by
  have hQ : Nonempty (PrimeSpectrum P.Quotient) := by
    obtain ⟨q⟩ := hS
    exact ⟨PrimeSpectrum.comap P.quotientEquiv.toRingHom q⟩
  have h := MvPolynomial.card_vars_le_ringKrullDim_quotient_add_card_relations
    P.relation (P.span_range_relation_eq_ker.symm ▸ hQ)
  rw [P.span_range_relation_eq_ker,
    ringKrullDim_eq_of_ringEquiv P.quotientEquiv.toRingEquiv] at h
  exact h

/-- An upper bound by the dimension of a finite presentation over a field is
sharp whenever the target spectrum is nonempty. -/
@[stacks 00ST "finite presentation dimension equality"]
theorem ringKrullDim_eq_dimension_of_le
    [Finite ι] [Finite σ] (P : Presentation k S ι σ)
    (hS : Nonempty (PrimeSpectrum S)) (hupper : ringKrullDim S ≤ P.dimension) :
    ringKrullDim S = P.dimension := by
  letI : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.mp hS
  have hnonbot : ringKrullDim S ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (0 : ℕ∞))
      (ringKrullDim_nonneg_of_nontrivial (R := S)))
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hnonbot
  have hlower := P.card_generators_le_ringKrullDim_add_card_relations hS
  rw [← hd] at hlower hupper ⊢
  refine le_antisymm hupper ?_
  change ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞)
  rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
  rw [ENat.coe_sub, tsub_le_iff_right]
  exact_mod_cast hlower

end Algebra.Presentation
