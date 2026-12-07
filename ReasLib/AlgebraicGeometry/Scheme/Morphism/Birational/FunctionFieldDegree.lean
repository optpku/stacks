module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Degree

/-!
# Function-field degrees of scheme morphisms

The degree owner lives in the function-field API.  This module remains as a
compatibility facade for the historical birational import path.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/- The historical theorem had a locally-finite-type hypothesis.  Keep that
  source-facing signature while delegating to the general finite-extension
  composition theorem. -/
theorem inducedFunctionFieldDegree_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    [IsDominant f] [IsDominant g]
    (hf : f.FiniteFunctionFieldExtension)
    (hg : g.FiniteFunctionFieldExtension) :
    (f ≫ g).inducedFunctionFieldDegree =
      f.inducedFunctionFieldDegree * g.inducedFunctionFieldDegree :=
  inducedFunctionFieldDegree_comp_of_finite f g hf hg

end AlgebraicGeometry.Scheme.Hom
