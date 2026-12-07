module

public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety
public import ReasLib.AlgebraicGeometry.GroupScheme.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.Basic

/-!
# Dimensions of abelian varieties
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k]

/-- The dimension of an abelian variety, as a natural number. -/
noncomputable def dimension (A : SchemeOverField k) [GrpObj A]
    [AlgebraicGeometry.AbelianVariety A] : ℕ :=
  SchemeOverField.dimension A

/-- The natural-number dimension of an abelian variety agrees with its topological Krull
dimension. -/
theorem topologicalKrullDim_eq_dimension (A : SchemeOverField k) [GrpObj A]
    [AlgebraicGeometry.AbelianVariety A] :
    topologicalKrullDim A.left = dimension A := by
  simpa [dimension] using SchemeOverField.topologicalKrullDim_eq_dimension A

end AlgebraicGeometry.AbelianVariety
