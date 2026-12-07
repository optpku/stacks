module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local compactness bridges

Small bridges between Mathlib's local compactness classes. The principal result
uses the natural `R1Space` hypothesis; Hausdorff spaces obtain it by instance
search.
-/

@[expose] public section

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Weak local compactness and local compactness agree in an `R₁` space. -/
@[stacks 08ZR "weak local compactness in R₁ spaces"]
theorem locallyCompactSpace_iff_weaklyLocallyCompactSpace [R1Space X] :
    LocallyCompactSpace X ↔ WeaklyLocallyCompactSpace X := by
  constructor
  · intro h
    -- Local instance justification (proof-local temporary data): install the local
    -- compactness premise to use the implication to weak local compactness.
    letI := h
    infer_instance
  · intro h
    -- Local instance justification (proof-local temporary data): install the weak local
    -- compactness premise to use the reverse implication in an R₁ space.
    letI := h
    infer_instance
