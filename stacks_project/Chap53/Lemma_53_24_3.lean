module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge.Decomposition

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.SchemeOverField

universe u

/- Lemma 53.24.3, corrected: the base-changed bridge is a finite scheme-theoretic union
of rational bridges, which may intersect. -/
-- The printed Stacks statement is false: V(T₀² + T₁²) over ℝ splits into two intersecting lines over ℂ.
@[stacks 0E65] #check (AlgebraicGeometry.RationalBridge.baseChange_decomposition :
  ∀ {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k) [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (B : RationalBridge X),
    Nonempty (RationalBridge.BaseChangeDecomposition K X B))
