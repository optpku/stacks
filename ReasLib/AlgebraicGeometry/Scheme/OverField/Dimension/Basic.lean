module

public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.Jacobson
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field

/-!
# Dimension of varieties over a field

The natural-number dimension is computed from the structure morphism at the generic point.
It agrees with topological Krull dimension for every variety over an arbitrary field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- The dimension of a variety over a field, measured at its generic point. -/
noncomputable def dimension (X : SchemeOverField k) [Variety X] : ℕ :=
  Int.toNat (X.hom.relativeDimensionFunction (fun _ ↦ 0) (genericPoint X.left))

/-- The relative-dimension function at the generic point equals the integer-valued
dimension of the variety. -/
theorem dimension_spec (X : SchemeOverField k) [Variety X] :
    (X.dimension : ℤ) =
      X.hom.relativeDimensionFunction (fun _ ↦ 0) (genericPoint X.left) := by
  simp [dimension, Scheme.Hom.relativeDimensionFunction]

/-- The topological Krull dimension of a variety over any field is its natural-number dimension.
No properness, smoothness, or algebraic closedness hypothesis is needed. -/
theorem topologicalKrullDim_eq_dimension (X : SchemeOverField k) [Variety X] :
    topologicalKrullDim X.left = (X.dimension : WithBot ℕ∞) := by
  let Z : X.left.IdealSheafData := ⊥
  letI : IsIntegral Z.subscheme := IsIntegral.of_isIso (inv Z.subschemeι)
  have hη : Z.subschemeι (genericPoint Z.subscheme) = genericPoint X.left :=
    Z.subschemeι.map_genericPoint_eq_of_isDominant
  have hd := X.hom.topologicalKrullDim_eq_relativeDimensionFunction_generic
    (fun _ ↦ 0) (fun _ _ ↦ rfl) Z
    ⟨genericPoint Z.subscheme, by simp [genericPoints_eq_singleton]⟩
  have he : topologicalKrullDim Z.subscheme = topologicalKrullDim X.left :=
    IsHomeomorph.topologicalKrullDim_eq _ Z.subschemeι.homeomorph.isHomeomorph
  rw [hη, he] at hd
  exact hd

end AlgebraicGeometry.SchemeOverField
