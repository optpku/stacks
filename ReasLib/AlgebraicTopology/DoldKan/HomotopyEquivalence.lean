module

public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import ReasLib.AlgebraicTopology.DoldKan.AlternatingFaceMapComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Compatibility alias for the normalized--alternating homotopy equivalence

Use Mathlib's `AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex`
for the canonical equivalence. This module retains the deprecated short name for compatibility.

@stack 019C
-/

@[expose] public section

open CategoryTheory
open AlgebraicTopology

noncomputable section

universe v u

namespace AlgebraicTopology.DoldKan

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The canonical homotopy equivalence from the normalized Moore complex to the alternating-face
complex of a simplicial object. Deprecated compatibility alias for Mathlib's canonical definition. -/
@[stacks 019C "normalized Moore to alternating-face homotopy equivalence",
  deprecated homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (since := "2026-11-14")]
noncomputable abbrev mooreEquiv {Y : SimplicialObject A} :
    HomotopyEquiv ((normalizedMooreComplex A).obj Y)
      ((alternatingFaceMapComplex A).obj Y) :=
  homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex

end AlgebraicTopology.DoldKan
