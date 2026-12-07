module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Relative.QuasiFinite

@[expose] public section

/-!
# Finite-type relative-dimension loci

For a finite-type algebra, this leaf provides the local neighborhood and basic-open
forms of upper semicontinuity for the relative-dimension locus.
-/

noncomputable section

open TopologicalSpace

universe u v

namespace RelativeDimensionAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Lemma 10.125.6, tag 00QH: if relative dimension at `q` is exactly `n`, then `q` has an open
neighborhood contained in the locus where relative dimension is at most `n`. -/
@[stacks 00QH "relative-dimension upper semicontinuity at a point"]
theorem exists_openNhdsOf_le_locus
    [Algebra.FiniteType R S] (n : ℕ) (q : PrimeSpectrum S)
    (hq : relativeDimensionAt R S q = (n : WithBot ℕ∞)) :
    ∃ U : OpenNhdsOf q, ∀ q' ∈ U, q' ∈ relativeDimensionAtLELocus R S n := by
  obtain ⟨g, hg, φ, hφ⟩ := exists_quasiFinite_polynomial_localizationAway n q hq
  letI : Algebra (MvPolynomial (Fin n) R) (Localization.Away g) := φ.toAlgebra
  letI : IsScalarTower R (MvPolynomial (Fin n) R) (Localization.Away g) :=
    IsScalarTower.of_algHom φ
  letI : Algebra.QuasiFinite (MvPolynomial (Fin n) R) (Localization.Away g) := hφ
  refine ⟨⟨PrimeSpectrum.basicOpen g, hg⟩, ?_⟩
  intro q' hq'
  have hqg : q' ∈ Set.range (PrimeSpectrum.comap
      (algebraMap S (Localization.Away g))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
    exact hq'
  obtain ⟨qg, rfl⟩ := hqg
  change relativeDimensionAt R S _ ≤ (n : WithBot ℕ∞)
  rw [← relativeDimensionAt_localizationAway_comap g qg]
  exact Algebra.QuasiFinite.relativeDimensionAt_le_of_mvPolynomial qg

/-- At a point where relative dimension is exactly `n`, a finite-type algebra has a principal
open neighborhood contained in the locus where relative dimension is at most `n`. -/
@[stacks 00QH "principal-open relative-dimension upper semicontinuity"]
theorem exists_basicOpen_subset_le_locus
    [Algebra.FiniteType R S] (n : ℕ) (q : PrimeSpectrum S)
    (hq : relativeDimensionAt R S q = (n : WithBot ℕ∞)) :
    ∃ g : S, g ∉ q.asIdeal ∧
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S)) ⊆
        relativeDimensionAtLELocus R S n := by
  obtain ⟨U, hU⟩ := exists_openNhdsOf_le_locus n q hq
  obtain ⟨_, ⟨g, rfl⟩, hqg, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open U.mem U.isOpen
  exact ⟨g, hqg, fun q' hq' ↦ hU q' (hgU hq')⟩

end RelativeDimensionAt

namespace RelativeDimensionAtLELocus

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A point of a finite-type bounded relative-dimension locus has an open neighborhood contained
in the same locus. -/
@[stacks 00QH "bounded relative-dimension locus has local neighborhoods"]
theorem exists_openNhdsOf_mem
    [Algebra.FiniteType R S] (n : ℕ) (q : PrimeSpectrum S)
    (hq : q ∈ relativeDimensionAtLELocus R S n) :
    ∃ U : OpenNhdsOf q, ∀ q' ∈ U, q' ∈ relativeDimensionAtLELocus R S n := by
  change relativeDimensionAt R S q ≤ (n : WithBot ℕ∞) at hq
  have hnonneg : (0 : WithBot ℕ∞) ≤ relativeDimensionAt R S q := by
    change 0 ≤ ⨅ U : OpenNhdsOf (fiberPrimeAt R S q), topologicalKrullDim U
    refine le_iInf fun U ↦ ?_
    let x : U := ⟨fiberPrimeAt R S q, U.mem⟩
    letI : Nonempty (IrreducibleCloseds U) :=
      ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_nonneg
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_of_gt ((WithBot.bot_lt_coe (0 : ℕ∞)).trans_le hnonneg))
  have hdn : d ≤ (n : ℕ∞) := by
    exact_mod_cast (hd.symm ▸ hq : (d : WithBot ℕ∞) ≤ (n : WithBot ℕ∞))
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hdn)
  have hdim : relativeDimensionAt R S q = (m : WithBot ℕ∞) :=
    hd.symm.trans (congrArg (fun a : ℕ∞ ↦ (a : WithBot ℕ∞)) hm.symm)
  have hmn : m ≤ n := by exact_mod_cast (hm.symm ▸ hdn)
  obtain ⟨U, hU⟩ := RelativeDimensionAt.exists_openNhdsOf_le_locus m q hdim
  refine ⟨U, fun q' hq' ↦ ?_⟩
  change relativeDimensionAt R S q' ≤ (n : WithBot ℕ∞)
  exact (show relativeDimensionAt R S q' ≤ (m : WithBot ℕ∞) from hU q' hq').trans
    (by exact_mod_cast hmn)

/-- A point of a finite-type bounded relative-dimension locus has a principal-open neighborhood
contained in the same locus. -/
@[stacks 00QH "principal-open refinement of a relative-dimension neighborhood"]
theorem exists_basicOpen_subset_of_mem
    [Algebra.FiniteType R S] (n : ℕ) (q : PrimeSpectrum S)
    (hq : q ∈ relativeDimensionAtLELocus R S n) :
    ∃ g : S, g ∉ q.asIdeal ∧
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S)) ⊆
        relativeDimensionAtLELocus R S n := by
  obtain ⟨U, hU⟩ := exists_openNhdsOf_mem n q hq
  obtain ⟨_, ⟨g, rfl⟩, hqg, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open U.mem U.isOpen
  exact ⟨g, hqg, fun q' hq' ↦ hU q' (hgU hq')⟩

end RelativeDimensionAtLELocus
