module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Graph
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Graphs of sections in relative curves.

The graph is kept as the categorical pullback graph.  The Cartier assertion is a
separate proposition, so downstream constructions can use the actual graph map and
only the geometric hypotheses needed for its Cartier property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace EffectiveCartierGraph

variable {S : Scheme.{u}} {X T : Over S}

/-- The graph of a section `T ⟶ X`, viewed in `T ×ₛ X`. -/
noncomputable abbrev graph (p : T ⟶ X) : T.left ⟶ pullback T.hom X.hom :=
  Over.graph p

@[simp, reassoc]
theorem graph_fst (p : T ⟶ X) :
    graph p ≫ pullback.fst T.hom X.hom = 𝟙 T.left :=
  Over.graph_fst p

@[simp, reassoc]
theorem graph_snd (p : T ⟶ X) :
    graph p ≫ pullback.snd T.hom X.hom = p.left :=
  Over.graph_snd p

/-- A section graph in a smooth relative curve is an effective Cartier divisor.

The separatedness hypothesis is exactly what supplies closedness of the graph; smooth
relative dimension one supplies invertibility of its ideal sheaf.
-/
theorem graph_isEffectiveCartierDivisor
    (p : T ⟶ X) [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] :
    IsEffectiveCartierDivisor (graph p) := by
  sorry

end EffectiveCartierGraph

end AlgebraicGeometry
