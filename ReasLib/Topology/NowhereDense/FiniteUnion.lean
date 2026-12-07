module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Tactic.CrossRefAttribute

import Mathlib.Topology.Closure

/-!
# Finite Unions of Nowhere Dense Sets

This leaf supplies the Boolean-finite closure API missing from Mathlib's
canonical predicate `IsNowhereDense`.

`IsNowhereDense.union` is vendored with the exact upstream signature and
`protected` status from `Mathlib.Topology.GDelta.Basic`, commit `d0207795ac79`.
Its proof uses the equivalent interior-union lemma available in mathlib v4.32.0.
TODO (mathlib bump): remove this vendored declaration and use the upstream theorem;
keep this module as the compatibility import (or a deprecated alias if needed).
-/

@[expose] public section

universe u

open Set

variable {X : Type u} [TopologicalSpace X]

namespace IsNowhereDense

/-- The union of two nowhere dense sets is nowhere dense. -/
protected lemma union {s t : Set X} (hs : IsNowhereDense s)
    (ht : IsNowhereDense t) : IsNowhereDense (s ∪ t) := by
  simp only [IsNowhereDense, closure_union] at hs ht ⊢
  exact (interior_union_isClosed_of_interior_empty isClosed_closure ht).trans hs

/-- Lemma 5.21.2: a finite union of nowhere dense subsets is nowhere dense. -/
@[stacks 03HO]
theorem sUnion {S : Set (Set X)} (hS : S.Finite)
    (h : ∀ s ∈ S, IsNowhereDense s) :
    IsNowhereDense (⋃₀ S) := sorry

end IsNowhereDense
