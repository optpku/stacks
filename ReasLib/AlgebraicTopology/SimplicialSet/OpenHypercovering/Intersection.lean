module

public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Topology.Sets.OpenCover
public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Matching
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Intersection conditions for open hypercoverings

This module owns the finite-intersection open-cover condition used by open hypercoverings.  The
compatibility predicate is explicit: Stacks' higher matching equation quantifies only over
compatible boundary tuples, while a compatible tuple may still have an empty matching fiber.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u v w

namespace SSet

namespace OpenHypercovering

variable {X : Type u} [TopologicalSpace X]
variable {n : ℕ} {In : Type v} {In1 : Type w}

end OpenHypercovering
end SSet

namespace TopologicalSpace.Opens

variable {X : Type u} [TopologicalSpace X]
variable {n : ℕ} {In : Type v} {In1 : Type w}

namespace IndexedIntersection

/-- The subtype of tuples selected by an indexed intersection's compatibility predicate. -/
abbrev CompatibleTuple
    (compatible : (Fin (n + 2) → In) → Prop) :=
  {i : Fin (n + 2) → In // compatible i}

end IndexedIntersection

/-- A finite indexed family of opens covers each compatible prescribed intersection.

This is the neutral lattice-level owner; hypercoverings use its boundary-compatible
specialization. -/
structure IndexedIntersection
    (d : Fin (n + 2) → In1 → In) (Un : In → Opens X) (Un1 : In1 → Opens X)
    (compatible : (Fin (n + 2) → In) → Prop) : Prop where
  /-- The matching level-`n + 1` opens cover the prescribed finite intersection. -/
  iInf_eq_iSup (i : IndexedIntersection.CompatibleTuple compatible) :
    (⨅ a, Un (i.1 a)) =
      iSup (fun j : SSet.OpenHypercovering.MatchingIndices d i.1 ↦ Un1 j)

end TopologicalSpace.Opens

namespace SSet

namespace OpenHypercovering

variable {X : Type u} [TopologicalSpace X]
variable {n : ℕ} {In : Type v} {In1 : Type w}

namespace Intersection

/-- The subtype of boundary tuples selected by an intersection condition's compatibility
predicate. -/
abbrev CompatibleTuple
    (compatible : (Fin (n + 2) → In) → Prop) :=
  TopologicalSpace.Opens.IndexedIntersection.CompatibleTuple compatible

end Intersection

/-- A generic indexed-intersection condition, exposed under the historical hypercovering path as a
thin bridge to `TopologicalSpace.Opens.IndexedIntersection`. -/
abbrev Intersection
    (d : Fin (n + 2) → In1 → In) (Un : In → Opens X) (Un1 : In1 → Opens X)
    (compatible : (Fin (n + 2) → In) → Prop) : Prop :=
  TopologicalSpace.Opens.IndexedIntersection d Un Un1 compatible

/-- The canonical hypercovering intersection condition, with compatibility fixed to the matching
boundary predicate of the index simplicial set. -/
@[stacks 01H4 "boundary-compatible hypercovering intersection"]
abbrev BoundaryIntersection
    {I : SSet.{v}} {n : ℕ}
    (Un : I.obj (op <| SimplexCategory.mk n) → Opens X)
    (Un1 : I.obj (op <| SimplexCategory.mk (n + 1)) → Opens X) : Prop :=
  Intersection
    (fun a j => I.δ a j) Un Un1 (Boundary.Compatible I)

namespace Intersection

/-- The matching-cover equality expressed as a supremum over the range of matching opens. -/
theorem iInf_eq_sSup
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (h : Intersection d Un Un1 compatible) (i : CompatibleTuple compatible) :
    (⨅ a, Un (i.1 a)) = sSup (Set.range (fun j : MatchingIndices d i.1 ↦ Un1 j)) := by
  rw [sSup_range]
  exact h.iInf_eq_iSup i

/-- A matching level-`n + 1` open lies in the corresponding finite intersection. -/
theorem matchingOpen_le_iInf
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (h : Intersection d Un Un1 compatible) (i : CompatibleTuple compatible)
    (j : MatchingIndices d i.1) :
    Un1 j ≤ ⨅ a, Un (i.1 a) := by
  rw [h.iInf_eq_iSup i]
  exact le_iSup (fun j : MatchingIndices d i.1 ↦ Un1 j) j

/-- A matching level-`n + 1` open lies in each factor of the corresponding finite intersection. -/
theorem matchingOpen_le
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (h : Intersection d Un Un1 compatible) (i : CompatibleTuple compatible)
    (j : MatchingIndices d i.1) (a : Fin (n + 2)) :
    Un1 j ≤ Un (i.1 a) := by
  exact le_trans (matchingOpen_le_iInf h i j) (iInf_le _ a)

/-- If there are no matching indices, the finite intersection they are required to cover is
empty.  Thus an empty matching family is permitted precisely at an empty intersection. -/
@[stacks 01H5 "empty matching covering"]
theorem iInf_eq_bot_of_isEmpty_matchingIndices
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (h : Intersection d Un Un1 compatible) (i : CompatibleTuple compatible)
    [IsEmpty (MatchingIndices d i.1)] :
    (⨅ a, Un (i.1 a)) = ⊥ := by
  rw [h.iInf_eq_iSup i]
  simp

/-- The empty-intersection consequence with an explicit proposition instead of an `IsEmpty`
instance.  This form is convenient for downstream statements that should not rebuild a local
instance for a matching fiber. -/
@[stacks 01H5 "empty matching fiber without a local instance"]
theorem iInf_eq_bot_of_not_nonempty
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (h : Intersection d Un Un1 compatible) (i : CompatibleTuple compatible)
    (h_empty : ¬ Nonempty (MatchingIndices d i.1)) :
    (⨅ a, Un (i.1 a)) = ⊥ := by
  letI : IsEmpty (MatchingIndices d i.1) := ⟨fun j => h_empty ⟨j⟩⟩
  exact iInf_eq_bot_of_isEmpty_matchingIndices h i

/-- An empty matching family covers a prescribed finite intersection whenever that intersection
is empty. -/
@[stacks 01H5 "empty matching covering"]
theorem emptyCover
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (i : CompatibleTuple compatible) (hi : (⨅ a, Un (i.1 a)) = ⊥)
    [IsEmpty (MatchingIndices d i.1)] :
    (⨅ a, Un (i.1 a)) = iSup (fun j : MatchingIndices d i.1 ↦ Un1 j) := by
  rw [hi]
  simp

/-- The empty matching-cover equality with an explicit proposition instead of an `IsEmpty`
instance. -/
@[stacks 01H5 "empty matching cover without a local instance"]
theorem emptyCover_of_not_nonempty
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (i : CompatibleTuple compatible) (hi : (⨅ a, Un (i.1 a)) = ⊥)
    (h_empty : ¬ Nonempty (MatchingIndices d i.1)) :
    (⨅ a, Un (i.1 a)) = iSup (fun j : MatchingIndices d i.1 ↦ Un1 j) := by
  letI : IsEmpty (MatchingIndices d i.1) := ⟨fun j => h_empty ⟨j⟩⟩
  exact emptyCover i hi

/-- A nonempty finite intersection covered by matching opens has at least one matching index. -/
theorem nonempty_matchingIndices_of_iInf_ne_bot
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (h : Intersection d Un Un1 compatible) (i : CompatibleTuple compatible)
    (hi : (⨅ a, Un (i.1 a)) ≠ ⊥) :
    Nonempty (MatchingIndices d i.1) := by
  by_contra h_empty
  exact hi (iInf_eq_bot_of_not_nonempty h i h_empty)

/-- Membership in a prescribed finite intersection is equivalent to membership in a matching open. -/
theorem mem_iInf_iff_exists
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (h : Intersection d Un Un1 compatible) (i : CompatibleTuple compatible) (x : X) :
    x ∈ (⨅ a, Un (i.1 a) : Opens X) ↔
      ∃ j : MatchingIndices d i.1, x ∈ Un1 j := by
  rw [h.iInf_eq_iSup i, Opens.mem_iSup]

/-- The matching-cover equality in finite-inf notation. -/
theorem eq_iSup
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (h : Intersection d Un Un1 compatible) (i : CompatibleTuple compatible) :
    Finset.univ.inf (fun a : Fin (n + 2) ↦ Un (i.1 a)) =
      iSup (fun j : MatchingIndices d i.1 ↦ Un1 j) := by
  rw [Finset.inf_univ_eq_iInf]
  exact h.iInf_eq_iSup i

/-- The matching-cover equality in finite-inf and set-indexed-supremum notation. -/
theorem eq_sSup
    {d : Fin (n + 2) → In1 → In} {Un : In → Opens X} {Un1 : In1 → Opens X}
    {compatible : (Fin (n + 2) → In) → Prop}
    (h : Intersection d Un Un1 compatible) (i : CompatibleTuple compatible) :
    Finset.univ.inf (fun a : Fin (n + 2) ↦ Un (i.1 a)) =
      sSup (Set.range (fun j : MatchingIndices d i.1 ↦ Un1 j)) := by
  rw [Finset.inf_univ_eq_iInf]
  exact iInf_eq_sSup h i

end Intersection

/-- The two-face specialization of the finite-intersection condition. -/
@[stacks 01H3 "pairwise hypercovering condition"]
abbrev PairwiseIntersection
    (d0 d1 : In1 → In) (U0 : In → Opens X) (U1 : In1 → Opens X) : Prop :=
  Intersection ![d0, d1] U0 U1 (fun _ : Fin 2 → In ↦ True)

namespace PairwiseIntersection

/-- The pairwise matching-cover equality attached to a two-face intersection condition. -/
theorem inf_eq_iSup
    {d0 d1 : In1 → In} {U0 : In → Opens X} {U1 : In1 → Opens X}
    (h : PairwiseIntersection d0 d1 U0 U1)
    (i0 i1 : In) :
    U0 i0 ⊓ U0 i1 =
      iSup (fun i : { i : In1 // d0 i = i0 ∧ d1 i = i1 } ↦ U1 i.1) := by
  calc
    U0 i0 ⊓ U0 i1 = ⨅ a : Fin 2, U0 (![i0, i1] a) := by
      apply le_antisymm
      · exact le_iInf (Fin.forall_fin_two.mpr ⟨inf_le_left, inf_le_right⟩)
      · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
    _ = iSup (fun j : MatchingIndices ![d0, d1] ![i0, i1] ↦ U1 j) :=
      h.iInf_eq_iSup ⟨![i0, i1], trivial⟩
    _ = _ := by
      apply le_antisymm
      · refine iSup_le fun j => ?_
        exact le_iSup_of_le ⟨j.1, j.2 0, j.2 1⟩ le_rfl
      · refine iSup_le fun j => ?_
        exact le_iSup_of_le ⟨j.1, Fin.forall_fin_two.mpr ⟨j.2.1, j.2.2⟩⟩ le_rfl

end PairwiseIntersection
end OpenHypercovering
end SSet
