module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.KrullDimension.Presentation
public import ReasLib.RingTheory.KrullDimension.Relative.FiniteType
public import ReasLib.RingTheory.KrullDimension.Relative.FinitePresentation
public import ReasLib.RingTheory.KrullDimension.Relative.Transport
public import ReasLib.RingTheory.RingHom.Fiber.Quotient

@[expose] public section

/-!
# Principal Charts of Relative Global Complete Intersections

@stack 00ST

This leaf turns dimension information for a fixed finite presentation into
relative-global-complete-intersection principal charts.  It deliberately
returns the canonical localization `Localization.Away g`; explicit
inverse-adjoining quotient models belong to source-facing companions.
-/

universe u v

namespace Algebra.Presentation.RelativeGlobal

open scoped Algebra.TensorProduct.Right

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {n c : ℕ}

private theorem relativeDimensionAt_le_fiberDimension (q : PrimeSpectrum S) :
    relativeDimensionAt R S q ≤ ringKrullDim ((q.asIdeal.under R).Fiber S) := by
  unfold relativeDimensionAt relativeDimensionAtWith topologicalKrullDimAt
  refine (iInf_le _ (⊤ : TopologicalSpace.OpenNhdsOf (fiberPrimeAt R S q))).trans ?_
  exact (topologicalKrullDim_subspace_le _ _).trans_eq
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

/-- A finite presentation produces a relative global complete-intersection
principal chart whenever the chart lies in its bounded relative-dimension
locus. -/
@[stacks 00ST "relative global complete intersection principal chart"]
theorem localizationAway_of_basicOpen_subset_relativeDimensionAtLELocus
    (P : Presentation R S (Fin n) (Fin c)) (hcard : c ≤ n) (g : S)
    (hbasic : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S)) ⊆
      relativeDimensionAtLELocus R S P.dimension) :
    Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g) := by
  classical
  let Q := (Presentation.localizationAway (Localization.Away g) g).comp P
  let e : Fin (n + 1) ≃ Unit ⊕ Fin n :=
    Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let e' : Fin (c + 1) ≃ Unit ⊕ Fin c :=
    Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let Q' := Q.reindex e e'
  have hdim : Q'.dimension = P.dimension := by
    simp [Presentation.dimension, Nat.card_eq_fintype_card]
  refine Presentation.toIsRelativeGlobalCompleteIntersection (P := Q') ?_
  intro p hp
  refine ⟨Nat.succ_le_succ hcard, ?_⟩
  have hupper := RelativeDimensionAtLELocus.fiberKrullDim_localizationAway_le g hbasic p
  have hsharp := (Q'.baseChange p.asIdeal.ResidueField).ringKrullDim_eq_dimension_of_le hp
    (by
      change ringKrullDim (p.asIdeal.Fiber (Localization.Away g)) ≤
        (Q'.dimension : WithBot ℕ∞)
      rw [hdim]
      exact hupper)
  simpa only [Presentation.dimension] using hsharp

/-- Lemma 10.136.10 (1), tag `00ST`, at the presentation level: expected
fiber dimensions over a closed base subscheme produce a relative global
complete-intersection principal chart that is the identity modulo that
subscheme. -/
@[stacks 00ST "relative global complete intersection chart over a closed base subscheme"]
theorem exists_localizationAway_of_fiberDimension_on_closedSet
    (P : Presentation R S (Fin n) (Fin c)) (hcard : c ≤ n) (I : Ideal R)
    (hdim : ∀ p : PrimeSpectrum R, I ≤ p.asIdeal →
      Nonempty (PrimeSpectrum (p.asIdeal.Fiber S)) →
        ringKrullDim (p.asIdeal.Fiber S) = P.dimension) :
    ∃ g : S, Ideal.Quotient.mk (Ideal.map (algebraMap R S) I) g = 1 ∧
      Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g) := by
  classical
  letI : Algebra.FinitePresentation R S := P.finitePresentation_of_isFinite
  let U := relativeDimensionAtLELocus R S P.dimension
  let K := Ideal.map (algebraMap R S) I
  have hclosed : ∀ q : PrimeSpectrum S, K ≤ q.asIdeal → q ∈ U := by
    intro q hq
    have hp : I ≤ (PrimeSpectrum.comap (algebraMap R S) q).asIdeal :=
      Ideal.map_le_iff_le_comap.mp hq
    have hnonempty : Nonempty (PrimeSpectrum ((q.asIdeal.under R).Fiber S)) :=
      ⟨fiberPrimeAt R S q⟩
    change relativeDimensionAt R S q ≤ (P.dimension : WithBot ℕ∞)
    rw [← hdim (PrimeSpectrum.comap (algebraMap R S) q) hp hnonempty]
    exact relativeDimensionAt_le_fiberDimension q
  have hopen : IsOpen U := RelativeDimensionAtLELocus.isOpen_of_finitePresentation P.dimension
  obtain ⟨J, hJ⟩ :=
    (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Uᶜ).mp hopen.isClosed_compl
  have hsup : J ⊔ K = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hmU := hclosed ⟨m, hm.isPrime⟩ (le_trans le_sup_right hle)
    have hmnotU : (⟨m, hm.isPrime⟩ : PrimeSpectrum S) ∈ Uᶜ := by
      rw [hJ]
      exact le_trans le_sup_left hle
    exact hmnotU hmU
  obtain ⟨g, hg, k, hk, hgk⟩ :=
    Submodule.mem_sup.mp (show (1 : S) ∈ J ⊔ K by rw [hsup]; trivial)
  have hmod : Ideal.Quotient.mk K g = 1 := by
    have hk0 : Ideal.Quotient.mk K k = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hk
    simpa only [map_add, map_one, hk0, add_zero] using congrArg (Ideal.Quotient.mk K) hgk
  refine ⟨g, hmod, localizationAway_of_basicOpen_subset_relativeDimensionAtLELocus P hcard g ?_⟩
  intro q hq
  by_contra hqU
  have hqJ : J ≤ q.asIdeal := by
    have : q ∈ Uᶜ := hqU
    rwa [hJ] at this
  exact hq (hqJ hg)

/-- Lemma 10.136.10 (2), tag `00ST`, at the presentation level: an expected
dimension fiber has a relative global complete-intersection principal chart
whose generator is a unit on that fiber. -/
@[stacks 00ST "relative global complete intersection chart at a base prime"]
theorem exists_localizationAway_of_fiberDimension_atPrime
    (P : Presentation R S (Fin n) (Fin c)) (hcard : c ≤ n) (p : PrimeSpectrum R)
    (hdim : ringKrullDim (p.asIdeal.Fiber S) = P.dimension) :
    ∃ g : S,
      IsUnit ((Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S) g) ∧
        Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g) := by
  classical
  letI : Algebra.FinitePresentation R S := P.finitePresentation_of_isFinite
  let U := relativeDimensionAtLELocus R S P.dimension
  have hpoint : ∀ q : PrimeSpectrum S,
      PrimeSpectrum.comap (algebraMap R S) q = p → q ∈ U := by
    intro q hp
    subst p
    change relativeDimensionAt R S q ≤ (P.dimension : WithBot ℕ∞)
    exact (relativeDimensionAt_le_fiberDimension q).trans_eq hdim
  have hopen : IsOpen U := RelativeDimensionAtLELocus.isOpen_of_finitePresentation P.dimension
  obtain ⟨J, hJ⟩ :=
    (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Uᶜ).mp hopen.isClosed_compl
  have hmap : J.map (algebraMap S (p.asIdeal.Fiber S)) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let q := (PrimeSpectrum.preimageEquivFiber R S p).symm ⟨m, hm.isPrime⟩
    have hqJ : J ≤ q.val.asIdeal := Ideal.map_le_iff_le_comap.mp hle
    have hqnotU : q.val ∈ Uᶜ := by
      rw [hJ]
      exact hqJ
    exact hqnotU (hpoint q.val q.property)
  let K := p.asIdeal.map (algebraMap R S)
  let π : S →+* S ⧸ K := Ideal.Quotient.mk K
  have h1 : (1 : p.asIdeal.Fiber S) ∈
      (J.map π).map (algebraMap (S ⧸ K) (p.asIdeal.Fiber S)) := by
    rw [Ideal.map_map]
    change (1 : p.asIdeal.Fiber S) ∈
      J.map ((algebraMap (S ⧸ K) (p.asIdeal.Fiber S)).comp (Ideal.Quotient.mk K))
    rw [Ideal.Fiber.quotientAlgebra_comp_quotientMap, hmap]
    trivial
  obtain ⟨⟨a, s⟩, hs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff
      (Ideal.Fiber.quotientDenominators (R := R) (S := S) p.asIdeal)
      (p.asIdeal.Fiber S)).mp h1
  obtain ⟨g, hgJ, hga⟩ :=
    (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp a.property
  have hgunit : IsUnit (algebraMap S (p.asIdeal.Fiber S) g) := by
    have haunit : IsUnit (algebraMap (S ⧸ K) (p.asIdeal.Fiber S) a.val) := by
      rw [← hs, one_mul]
      exact IsLocalization.map_units (p.asIdeal.Fiber S) s
    rw [← hga] at haunit
    exact haunit
  refine ⟨g, hgunit,
    localizationAway_of_basicOpen_subset_relativeDimensionAtLELocus P hcard g ?_⟩
  intro q hq
  by_contra hqU
  have hqJ : J ≤ q.asIdeal := by
    have : q ∈ Uᶜ := hqU
    rwa [hJ] at this
  exact hq (hqJ hgJ)

/-- Lemma 10.136.10 (3), tag `00ST`, at the presentation level: expected
relative dimension at a target prime produces a relative global
complete-intersection principal neighborhood of that prime. -/
@[stacks 00ST "relative global complete intersection chart at a target prime"]
theorem exists_localizationAway_of_relativeDimensionAt
    (P : Presentation R S (Fin n) (Fin c)) (hcard : c ≤ n) (q : PrimeSpectrum S)
    (hdim : relativeDimensionAt R S q = P.dimension) :
    ∃ g : S, g ∉ q.asIdeal ∧
      Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g) := by
  letI : Algebra.FinitePresentation R S := P.finitePresentation_of_isFinite
  obtain ⟨g, hg, hbasic⟩ :=
    RelativeDimensionAt.exists_basicOpen_subset_le_locus P.dimension q hdim
  exact ⟨g, hg, localizationAway_of_basicOpen_subset_relativeDimensionAtLELocus P hcard g hbasic⟩

end Algebra.Presentation.RelativeGlobal
