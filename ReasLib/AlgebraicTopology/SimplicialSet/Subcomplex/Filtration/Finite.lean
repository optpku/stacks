module

public import ReasLib.AlgebraicTopology.SimplicialSet.Subcomplex.Filtration
public import Mathlib.SetTheory.Cardinal.Finite

/-!
@stack 018S

# Finite filtrations by missing simplices

This file isolates the finiteness and cardinality layer used to construct a finite
single-simplex filtration. The underlying attachment-valued filtration API does not depend on
these imports.
-/

@[expose] public section

open CategoryTheory

universe u

namespace SSet.Subcomplex

variable {V : SSet.{u}}

namespace N

/-- The missing nondegenerate simplices of a subcomplex of a finite simplicial set form a
finite type. -/
@[stacks 018S "finiteness of missing nondegenerate simplices"]
instance finite (U : V.Subcomplex) [V.Finite] : Finite U.N := by
  exact Finite.of_injective (fun x : U.N ↦ x.toN) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    cases h
    rfl)

/-- A finite nonempty type of missing simplices has a simplex of minimal dimension. -/
@[stacks 018S "existence of a minimal-dimensional missing simplex"]
theorem exists_isMinDim (U : V.Subcomplex) [Finite U.N] (hU : Nonempty U.N) :
    ∃ x : U.N, x.IsMinDim := by
  obtain ⟨x, hx⟩ := Set.Finite.exists_minimalFor
    (fun y : U.N ↦ y.dim) (Set.univ : Set U.N) Set.finite_univ Set.univ_nonempty
  refine ⟨x, ?_⟩
  intro y
  exact Nat.le_of_not_gt (fun hyx ↦
    (Nat.not_le_of_lt hyx) (hx.2 (Set.mem_univ _) (Nat.le_of_lt hyx)))

/-- Adjoining a missing simplex strictly decreases the number of missing nondegenerate
simplices. -/
@[stacks 018S "cardinality decrease after adjoining a missing simplex"]
theorem adjoinCard_lt (x : U.N) [Finite U.N] :
    Nat.card (U ⊔ Subcomplex.ofSimplex x.simplex).N < Nat.card U.N := by
  letI := Fintype.ofFinite U.N
  letI : Finite (U ⊔ Subcomplex.ofSimplex x.simplex).N :=
    Finite.of_injective (fun y ↦ x.adjoinEmbedding y) x.adjoinEmbedding.injective
  letI := Fintype.ofFinite (U ⊔ Subcomplex.ofSimplex x.simplex).N
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_not_surjective
      (fun y : (U ⊔ Subcomplex.ofSimplex x.simplex).N ↦ x.adjoinEmbedding y)
      x.adjoinEmbedding.injective x.adjoinEmbedding_not_surjective

/-- The type of missing nondegenerate simplices is empty exactly when the subcomplex is the
whole simplicial set. -/
@[stacks 018S "top subcomplex characterized by missing simplices"]
theorem isEmpty_iff_eq_top (U : V.Subcomplex) :
    IsEmpty U.N ↔ U = ⊤ := by
  constructor
  · intro h
    rw [Subcomplex.eq_top_iff_contains_nonDegenerate]
    intro n y hy
    by_contra hyU
    exact isEmpty_iff.mp h ⟨SSet.N.mk y hy, hyU⟩
  · rintro rfl
    exact ⟨fun x ↦ x.notMem (Set.mem_univ _)⟩

end N

namespace singleSimplex

/-- Every subcomplex of a finite simplicial set admits an attachment-valued finite filtration to
the whole simplicial set. -/
@[stacks 018S "filtration by single-simplex extensions"]
theorem existsFiltration {V : SSet.{u}} [V.Finite]
    (U : V.Subcomplex) :
    ∃ F : Filtration V,
      F.head = U ∧ F.last = (⊤ : V.Subcomplex) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ U : V.Subcomplex, Nat.card U.N = n →
      ∃ F : Filtration V, F.head = U ∧ F.last = (⊤ : V.Subcomplex)
  have hP : P (Nat.card U.N) := by
    refine Nat.strong_induction_on (Nat.card U.N) ?_
    intro n ih W hW
    by_cases htop : W = ⊤
    · subst htop
      exact ⟨Filtration.singleton ⊤, rfl, rfl⟩
    · have hnon : Nonempty W.N := by
        rw [← not_isEmpty_iff]
        intro hempty
        exact htop ((N.isEmpty_iff_eq_top W).mp hempty)
      obtain ⟨x, hx⟩ := N.exists_isMinDim W hnon
      let W' : V.Subcomplex := W ⊔ Subcomplex.ofSimplex x.simplex
      have hlt : Nat.card W'.N < n := by
        rw [← hW]
        simpa [W'] using N.adjoinCard_lt x
      obtain ⟨F, hFhead, hFlast⟩ := ih (Nat.card W'.N) hlt W' rfl
      let A : singleSimplex.Attachment W W' :=
        singleSimplex.Attachment.adjoin x hx.boundaryRangeLE
      let A' : singleSimplex.Attachment W F.head := hFhead.symm ▸ A
      exact ⟨F.cons A', by simpa using hFhead, by simpa using hFlast⟩
  exact hP U rfl

/-- The proposition-valued relation-series form of the finite single-simplex filtration
theorem. -/
@[stacks 018S "relation-series form of the single-simplex filtration"]
theorem existsRelSeries {V : SSet.{u}} [V.Finite]
    (U : V.Subcomplex) :
    ∃ s : RelSeries (singleSimplex.extensionRel V),
      s.head = U ∧ s.last = (⊤ : V.Subcomplex) := by
  obtain ⟨F, hhead, hlast⟩ := existsFiltration U
  exact ⟨F.toRelSeries, by simpa using hhead, by simpa using hlast⟩

end singleSimplex

end SSet.Subcomplex
