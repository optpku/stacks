module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Fiber Dimension of Submersive Presentations

This leaf records the dimension of a nonempty fiber of a submersive
presentation.  The statement is intrinsic to the presentation and does not
depend on a choice of finite indexing equivalence.
-/

universe u v w x

namespace MvPolynomial

/-- Every maximal ideal of a polynomial algebra over a field has height equal to
its number of variables. -/
theorem height_eq_natCard_of_isMaximal
    {k : Type u} [Field k] {ι : Type w} [Finite ι]
    (P : Ideal (MvPolynomial ι k)) [P.IsMaximal] : P.height = Nat.card ι := by
  classical
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let f := (renameEquiv k e).toRingEquiv
    haveI : (P.comap f).IsMaximal := Ideal.comap_isMaximal_of_surjective f f.surjective
    rw [← f.height_comap P, ih, Nat.card_congr e]
  | h_empty =>
    have h := P.height_le_ringKrullDim_of_isPrime
    rw [ringKrullDim_eq_of_ringEquiv (isEmptyRingEquiv k _),
      ringKrullDim_eq_zero_of_field k] at h
    simpa using le_antisymm (WithBot.coe_le_coe.mp h) bot_le
  | @h_option α _ ih =>
    let f := (optionEquivLeft k α).symm.toRingEquiv
    let Q := P.comap f
    haveI : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective f f.surjective
    haveI : (Q.under (MvPolynomial α k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    rw [← f.height_comap P,
      Polynomial.height_eq_height_add_one (Q.under (MvPolynomial α k)) Q,
      ih]
    simp

end MvPolynomial

namespace Algebra.QuasiFinite

/-- A nonzero flat, finite-type, quasi-finite algebra over a polynomial algebra
has dimension equal to the number of polynomial variables. -/
theorem ringKrullDim_eq_natCard_of_flat_mvPolynomial
    {k : Type u} [Field k] {ι : Type w} [Finite ι]
    {B : Type v} [CommRing B] [Nontrivial B]
    [Algebra (MvPolynomial ι k) B] [Algebra.FiniteType (MvPolynomial ι k) B]
    [Algebra.QuasiFinite (MvPolynomial ι k) B] [Module.Flat (MvPolynomial ι k) B] :
    ringKrullDim B = Nat.card ι := by
  classical
  let A := MvPolynomial ι k
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hstrict : StrictMono f := by
    intro a b hab
    refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
    intro heq
    have heq' : a.asIdeal.under A = b.asIdeal.under A := congrArg PrimeSpectrum.asIdeal heq
    exact hab.ne (PrimeSpectrum.ext
      (Algebra.QuasiFinite.eq_of_le_of_under_eq a.asIdeal b.asIdeal hab.le heq'))
  have hheight (q : PrimeSpectrum B) : Order.height q = Order.height (f q) := by
    apply Order.height_eq_of_strictMono f hstrict
    intro a b hab
    obtain ⟨P, hP, hprime, hover⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt a.asIdeal hab
    exact ⟨⟨P, hprime⟩, hP, PrimeSpectrum.ext hover.over.symm⟩
  apply le_antisymm
  · calc
      ringKrullDim B ≤ ringKrullDim A := Order.krullDim_le_of_strictMono f hstrict
      _ = Nat.card ι := by
        simp [A, MvPolynomial.ringKrullDim_of_isNoetherianRing,
          ringKrullDim_eq_zero_of_field]
  · obtain ⟨q, hq, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
    letI := hq
    letI := Ideal.Quotient.field q
    haveI : Module.Finite A (B ⧸ q) := finite_of_finite_type_of_isJacobsonRing A (B ⧸ q)
    haveI hm : (q.under A).IsMaximal := by
      have h := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
        (R := A) (S := B ⧸ q) (⊥ : Ideal (B ⧸ q))
      have heq : Ideal.comap (algebraMap A (B ⧸ q)) ⊥ = q.under A := by
        ext a
        change (algebraMap B (B ⧸ q)) ((algebraMap A B) a) = 0 ↔
          (algebraMap A B) a ∈ q
        exact Ideal.Quotient.eq_zero_iff_mem
      rwa [heq] at h
    have hdim := (⟨q, hq.isPrime⟩ : PrimeSpectrum B).height_eq_orderHeight
    have hdim' := (f ⟨q, hq.isPrime⟩).height_eq_orderHeight
    have heq : q.height = Nat.card ι := by
      rw [hdim, hheight, ← hdim']
      exact MvPolynomial.height_eq_natCard_of_isMaximal (q.under A)
    simpa [heq] using q.height_le_ringKrullDim_of_isPrime

end Algebra.QuasiFinite

namespace Algebra.SubmersivePresentation

variable {R : Type u} {S : Type v} {ι : Type w} {σ : Type x}
variable [CommRing R] [CommRing S] [Algebra R S]

/-- Lemma 10.137.6 (5), tag `00T7`: every nonempty fiber of a submersive
presentation has Krull dimension equal to its presentation dimension. -/
@[stacks 00T7 "fiber dimension of a submersive presentation"]
theorem fiber_ringKrullDim_eq_dimension
    [Finite ι] [Finite σ] (P : SubmersivePresentation R S ι σ) (p : PrimeSpectrum R)
    (hp : Nonempty (PrimeSpectrum (p.asIdeal.Fiber S))) :
    ringKrullDim (p.asIdeal.Fiber S) = P.dimension := by
  letI := PrimeSpectrum.nonempty_iff_nontrivial.mp hp
  letI : Algebra.IsStandardSmoothOfRelativeDimension P.dimension
      p.asIdeal.ResidueField (p.asIdeal.Fiber S) :=
    (P.baseChange p.asIdeal.ResidueField).isStandardSmoothOfRelativeDimension rfl
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial
    P.dimension p.asIdeal.ResidueField (p.asIdeal.Fiber S)
  letI := g.toRingHom.toAlgebra
  letI : Algebra.Etale (MvPolynomial (Fin P.dimension) p.asIdeal.ResidueField)
      (p.asIdeal.Fiber S) := hg
  simpa using Algebra.QuasiFinite.ringKrullDim_eq_natCard_of_flat_mvPolynomial
    (k := p.asIdeal.ResidueField) (ι := Fin P.dimension) (B := p.asIdeal.Fiber S)

end Algebra.SubmersivePresentation
