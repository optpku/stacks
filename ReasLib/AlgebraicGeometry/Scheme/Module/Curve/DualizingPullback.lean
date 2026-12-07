module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.RiemannRoch

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-!
Stacks tag 0E7P (`curves.tex`, lemma-contract-gorenstein-canonical) allows an
arbitrary integer exponent in hypothesis (3). The positive-power result below
is a corrected variant, not a complete formalization of that statement.

The unrestricted statement is false: over an algebraically closed field, let
`X` be two copies of the projective line meeting transversely in one point, and
contract one component to obtain `Y = ℙ¹`. The structure-sheaf and higher-direct-image
conditions hold. The inverse dualizing sheaf restricts to `O(1)` on both components,
is globally generated, and has vanishing first cohomology. However, the pullback
of the target dualizing sheaf has degree zero on the contracted component,
whereas the source dualizing sheaf has degree minus one there.
The source proof applies a tensor power to a morphism of line bundles and
recovers its invertibility; this argument requires a positive exponent.

The finite case needs no tensor-power condition: a finite morphism whose
structure-sheaf map is an isomorphism is itself an isomorphism. We separate this
case from the positive-power contraction case. The existing chapter facade's
`@[stacks 0E7P]` association therefore needs qualification as a corrected variant.
-/

/-- Finite morphisms preserving the structure sheaf, or contractions satisfying the
positive-power hypotheses, preserve the curve dualizing module under pullback.
The finite branch has no cohomology or tensor-power requirement. -/
theorem curveDualizingModule_pullback_isomorphic_of_finite_or_positive_power
    {k : Type u} [Field k] (X Y : SchemeOverField k) (c : X ⟶ Y)
    [IsProper X.hom] [IsProper Y.hom] [IsReduced X.left] [IsReduced Y.left]
    [Scheme.Gorenstein X.left] [Scheme.Gorenstein Y.left]
    [EquidimensionalSpace X.left] [EquidimensionalSpace Y.left]
    [Fact (topologicalKrullDim X.left = 1)] [Fact (topologicalKrullDim Y.left = 1)]
    (h_structure :
      IsIso (RingedSpace.Hom.commRingSheafPushforwardMap c.left.toShHom))
    (h_cases : IsFinite c.left ∨
      (IsZero (RingedSpace.Hom.higherDirectImageModule c.left.toShHom
        (SheafOfModules.unit X.left.ringCatSheaf) 1) ∧
      ∃ m : ℤ, 0 < m ∧
        IsZero (Scheme.Hom.cohomology X.hom
          (Scheme.Modules.tensorPowerInt (curveDualizingModule X.hom) m) 1) ∧
        SheafOfModules.IsGloballyGenerated
          (Scheme.Modules.tensorPowerInt (curveDualizingModule X.hom) m))) :
    IsIsomorphic
      ((Scheme.Modules.pullback c.left).obj (curveDualizingModule Y.hom))
      (curveDualizingModule X.hom) := sorry

/-- The finite case of the dualizing pullback statement: preservation of the structure
sheaf makes the finite morphism an isomorphism. In particular this covers the finite
case of Stacks 0E7P for every integer exponent allowed by its hypothesis (3), without
requiring that hypothesis or the first higher-direct-image condition. -/
theorem curveDualizingModule_pullback_isomorphic_of_finite
    {k : Type u} [Field k] (X Y : SchemeOverField k) (c : X ⟶ Y)
    [IsProper X.hom] [IsProper Y.hom] [IsReduced X.left] [IsReduced Y.left]
    [Scheme.Gorenstein X.left] [Scheme.Gorenstein Y.left]
    [EquidimensionalSpace X.left] [EquidimensionalSpace Y.left]
    [Fact (topologicalKrullDim X.left = 1)] [Fact (topologicalKrullDim Y.left = 1)]
    [IsFinite c.left]
    (h_structure :
      IsIso (RingedSpace.Hom.commRingSheafPushforwardMap c.left.toShHom)) :
    IsIsomorphic
      ((Scheme.Modules.pullback c.left).obj (curveDualizingModule Y.hom))
      (curveDualizingModule X.hom) :=
  curveDualizingModule_pullback_isomorphic_of_finite_or_positive_power
    X Y c h_structure (Or.inl inferInstance)

/-- The positive-power correction of Stacks 0E7P. This retains the contraction case
but is not equivalent to the source's unrestricted integer-power hypothesis. -/
theorem curveDualizingModule_pullback_isomorphic
    {k : Type u} [Field k] (X Y : SchemeOverField k) (c : X ⟶ Y)
    [IsProper X.hom] [IsProper Y.hom] [IsReduced X.left] [IsReduced Y.left]
    [Scheme.Gorenstein X.left] [Scheme.Gorenstein Y.left]
    [EquidimensionalSpace X.left] [EquidimensionalSpace Y.left]
    [Fact (topologicalKrullDim X.left = 1)] [Fact (topologicalKrullDim Y.left = 1)]
    (h_structure :
      IsIso (RingedSpace.Hom.commRingSheafPushforwardMap c.left.toShHom))
    (h_R1 :
      IsZero (RingedSpace.Hom.higherDirectImageModule c.left.toShHom
        (SheafOfModules.unit X.left.ringCatSheaf) 1))
    (h_power :
      ∃ m : ℤ, 0 < m ∧
        IsZero (Scheme.Hom.cohomology X.hom
          (Scheme.Modules.tensorPowerInt (curveDualizingModule X.hom) m) 1) ∧
          SheafOfModules.IsGloballyGenerated
            (Scheme.Modules.tensorPowerInt (curveDualizingModule X.hom) m)) :
    IsIsomorphic
      ((Scheme.Modules.pullback c.left).obj (curveDualizingModule Y.hom))
      (curveDualizingModule X.hom) :=
  curveDualizingModule_pullback_isomorphic_of_finite_or_positive_power
    X Y c h_structure (Or.inr ⟨h_R1, h_power⟩)

end AlgebraicGeometry.SchemeOverField

end
