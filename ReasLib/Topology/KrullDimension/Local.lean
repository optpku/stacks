module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local topological Krull dimension

This module owns the local Krull dimension of a point of a topological space and its basic
specialization and transport API.
-/

@[expose] public section

universe u v

open Set TopologicalSpace Order

variable {X : Type u} [TopologicalSpace X]

/-- The poset of irreducible closed subsets is empty exactly when the ambient space is empty. -/
theorem isEmpty_irreducibleCloseds_iff :
    IsEmpty (IrreducibleCloseds X) ↔ IsEmpty X := by
  constructor
  · intro h
    exact ⟨fun x ↦ h.false
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  · intro h
    exact ⟨fun Z ↦ by
      obtain ⟨x, _⟩ := Z.isIrreducible.nonempty
      exact h.false x⟩

/-- The topological Krull dimension is bottom exactly for an empty space. -/
theorem topologicalKrullDim_eq_bot_iff :
    topologicalKrullDim X = ⊥ ↔ IsEmpty X := by
  rw [topologicalKrullDim, krullDim_eq_bot_iff, isEmpty_irreducibleCloseds_iff]

/-- The local topological Krull dimension at `x`, computed as the infimum of the dimensions of
its open neighbourhoods. -/
@[stacks 0055 "local Krull dimension at a point"]
noncomputable def topologicalKrullDimAt (x : X) : WithBot ℕ∞ :=
  ⨅ U : OpenNhdsOf x, topologicalKrullDim U

/-- The local topological Krull dimension is attained by an open neighbourhood and is bounded by
the dimension of every open neighbourhood. -/
theorem isLeast_topologicalKrullDimAt (x : X) :
    IsLeast (Set.range fun U : OpenNhdsOf x ↦ topologicalKrullDim U)
      (topologicalKrullDimAt x) := by
  exact ⟨ciInf_mem _, by
    rintro _ ⟨U, rfl⟩
    exact iInf_le _ U⟩

/-- The local topological Krull dimension is bounded above by every open neighbourhood
dimension. -/
theorem topologicalKrullDimAt_le (x : X) (U : OpenNhdsOf x) :
    topologicalKrullDimAt x ≤ topologicalKrullDim U := by
  exact iInf_le _ U

/-- Some open neighbourhood realizes the local topological Krull dimension. -/
theorem exists_openNhdsOf_topologicalKrullDimAt_eq (x : X) :
    ∃ U : OpenNhdsOf x, topologicalKrullDimAt x = topologicalKrullDim U := by
  obtain ⟨U, hU⟩ := (isLeast_topologicalKrullDimAt x).1
  exact ⟨U, hU.symm⟩

/-- Local topological Krull dimension is monotone along specialization. -/
theorem Specializes.topologicalKrullDimAt_le {x y : X} (hxy : x ⤳ y) :
    topologicalKrullDimAt x ≤ topologicalKrullDimAt y := by
  refine le_iInf fun U ↦ ?_
  exact _root_.topologicalKrullDimAt_le x ⟨U.toOpens, hxy.mem_open U.isOpen U.mem⟩

section Transport

variable {Y : Type v} [TopologicalSpace Y]

/-- An open embedding preserves local topological Krull dimension. -/
theorem topologicalKrullDimAt_eq_of_isOpenEmbedding
    {f : X → Y} (hf : Topology.IsOpenEmbedding f) (x : X) :
    topologicalKrullDimAt (f x) = topologicalKrullDimAt x := by
  apply le_antisymm
  · refine le_iInf fun U ↦ ?_
    let V : OpenNhdsOf (f x) :=
      ⟨⟨f '' (U : Set X), hf.isOpenMap _ U.isOpen⟩, ⟨x, U.mem, rfl⟩⟩
    exact (topologicalKrullDimAt_le (f x) V).trans_eq
      ((hf.isEmbedding.homeomorphImage (U : Set X)).isHomeomorph.topologicalKrullDim_eq.symm)
  · refine le_iInf fun V ↦ ?_
    let U : OpenNhdsOf x :=
      ⟨⟨f ⁻¹' (V : Set Y), V.isOpen.preimage hf.continuous⟩, V.mem⟩
    exact (topologicalKrullDimAt_le x U).trans
      (hf.isEmbedding.isInducing.restrictPreimage (V : Set Y)).topologicalKrullDim_le

/-- Passing to an open subspace preserves local topological Krull dimension. -/
theorem topologicalKrullDimAt_subtype_eq_of_isOpen
    {U : Set X} (hU : IsOpen U) (x : U) :
    topologicalKrullDimAt x = topologicalKrullDimAt (x : X) := by
  exact (topologicalKrullDimAt_eq_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal x).symm

/-- A homeomorphism preserves local topological Krull dimension. -/
theorem topologicalKrullDimAt_eq_of_homeomorph (e : X ≃ₜ Y) (x : X) :
    topologicalKrullDimAt (e x) = topologicalKrullDimAt x := by
  exact topologicalKrullDimAt_eq_of_isOpenEmbedding e.isOpenEmbedding x

end Transport

/-- Local topological Krull dimension is bounded above by the dimension of the ambient space. -/
theorem topologicalKrullDimAt_le_topologicalKrullDim (x : X) :
    topologicalKrullDimAt x ≤ topologicalKrullDim X := by
  exact (topologicalKrullDimAt_le x ⊤).trans (topologicalKrullDim_subspace_le X _)

/-- Global topological Krull dimension is the supremum of the local dimensions at all points. -/
@[stacks 0B7I "global topological Krull dimension as a supremum of local dimensions"]
theorem topologicalKrullDim_eq_iSup_topologicalKrullDimAt :
    topologicalKrullDim X = ⨆ x : X, topologicalKrullDimAt x := by
  apply le_antisymm
  · change krullDim (IrreducibleCloseds X) ≤ _
    rw [krullDim]
    refine iSup_le fun c ↦ ?_
    obtain ⟨x, hx⟩ := c.head.isIrreducible.nonempty
    refine le_iSup_of_le x (le_iInf fun U ↦ ?_)
    let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding
      (Subtype.val : U → X) U.isOpen.isOpenEmbedding_subtypeVal
    let d : LTSeries {Z : IrreducibleCloseds X |
        ((Subtype.val : U → X) ⁻¹' (Z : Set X)).Nonempty} :=
      LTSeries.mk c.length (fun i ↦ ⟨c i, ⟨⟨x, U.mem⟩, c.head_le i hx⟩⟩)
        (fun i j hij ↦ c.strictMono hij)
    exact (d.map e.symm e.symm.strictMono).length_le_krullDim
  · exact iSup_le topologicalKrullDimAt_le_topologicalKrullDim

/-- Local topological Krull dimension is nonnegative. -/
theorem topologicalKrullDimAt_nonneg (x : X) :
    0 ≤ topologicalKrullDimAt x := by
  refine le_iInf fun U ↦ ?_
  have h : Nonempty (IrreducibleCloseds U) :=
    ⟨⟨closure {⟨x, U.mem⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact krullDim_nonneg

/-- Local topological Krull dimension is never bottom. -/
@[simp]
theorem topologicalKrullDimAt_ne_bot (x : X) :
    topologicalKrullDimAt x ≠ ⊥ := by
  exact ne_of_gt (lt_of_lt_of_le (by simp) (topologicalKrullDimAt_nonneg x))
