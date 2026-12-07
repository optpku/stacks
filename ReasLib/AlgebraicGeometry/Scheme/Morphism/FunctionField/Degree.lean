module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degrees of function-field extensions induced by scheme morphisms

This module owns the numerical degree attached to a particular dominant
morphism.  Every algebra structure used below is the canonical structure
induced by that morphism's map on function fields.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A dominant morphism of integral schemes has a finite function-field
extension when its induced algebra is finite-dimensional. -/
def FiniteFunctionFieldExtension {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] : Prop :=
  letI : Algebra Y.functionField X.functionField :=
    f.functionFieldAlgebra f.map_genericPoint_eq_of_isDominant
  FiniteDimensional Y.functionField X.functionField

/-- Unfolding the definition exposes the canonical algebra induced by `f`. -/
theorem finiteFunctionFieldExtension_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    f.FiniteFunctionFieldExtension ↔
      letI : Algebra Y.functionField X.functionField :=
        f.functionFieldAlgebra f.map_genericPoint_eq_of_isDominant
      FiniteDimensional Y.functionField X.functionField :=
  Iff.rfl

/-- Finite function-field extensions compose. -/
theorem finiteFunctionFieldExtension_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [IsDominant f] [IsDominant g]
    (hf : f.FiniteFunctionFieldExtension)
    (hg : g.FiniteFunctionFieldExtension) :
    (f ≫ g).FiniteFunctionFieldExtension := by
  letI : Algebra Y.functionField X.functionField :=
    f.functionFieldAlgebra f.map_genericPoint_eq_of_isDominant
  letI : Algebra Z.functionField Y.functionField :=
    g.functionFieldAlgebra g.map_genericPoint_eq_of_isDominant
  letI : Algebra Z.functionField X.functionField :=
    (f ≫ g).functionFieldAlgebra (f ≫ g).map_genericPoint_eq_of_isDominant
  letI : IsScalarTower Z.functionField Y.functionField X.functionField :=
    functionFieldAlgebra_isScalarTower f g
      f.map_genericPoint_eq_of_isDominant g.map_genericPoint_eq_of_isDominant
      (f ≫ g).map_genericPoint_eq_of_isDominant
  letI : FiniteDimensional Y.functionField X.functionField :=
    (finiteFunctionFieldExtension_iff f).mp hf
  letI : FiniteDimensional Z.functionField Y.functionField :=
    (finiteFunctionFieldExtension_iff g).mp hg
  letI : FiniteDimensional Z.functionField X.functionField :=
    FiniteDimensional.trans Z.functionField Y.functionField X.functionField
  change FiniteDimensional Z.functionField X.functionField
  infer_instance

/-- The degree of the extension canonically induced by a dominant morphism.
Any ambient algebra structure is ignored: the scalar action is induced by `f`. -/
@[stacks 02NY]
noncomputable def inducedFunctionFieldDegree {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] : ℕ :=
  letI : Algebra Y.functionField X.functionField :=
    f.functionFieldAlgebra f.map_genericPoint_eq_of_isDominant
  Module.finrank Y.functionField X.functionField

/-- The induced degree is the finrank for the algebra canonically induced by
`f`. -/
theorem inducedFunctionFieldDegree_eq_finrank {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    f.inducedFunctionFieldDegree =
      letI : Algebra Y.functionField X.functionField :=
        f.functionFieldAlgebra f.map_genericPoint_eq_of_isDominant
      Module.finrank Y.functionField X.functionField :=
  rfl

/-- A finite induced function-field extension has positive degree. -/
theorem inducedFunctionFieldDegree_pos {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f]
    (hf : f.FiniteFunctionFieldExtension) :
    0 < f.inducedFunctionFieldDegree := by
  letI : Algebra Y.functionField X.functionField :=
    f.functionFieldAlgebra f.map_genericPoint_eq_of_isDominant
  letI : FiniteDimensional Y.functionField X.functionField :=
    (finiteFunctionFieldExtension_iff f).mp hf
  exact Module.finrank_pos

/-- Degrees multiply for a composite of finite induced function-field
extensions. Only the canonical scalar tower and the two finite extensions
are required. -/
@[stacks 02NZ]
theorem inducedFunctionFieldDegree_comp_of_finite
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [IsDominant f] [IsDominant g]
    (hf : f.FiniteFunctionFieldExtension)
    (hg : g.FiniteFunctionFieldExtension) :
    (f ≫ g).inducedFunctionFieldDegree =
      f.inducedFunctionFieldDegree * g.inducedFunctionFieldDegree := by
  letI : Algebra Y.functionField X.functionField :=
    f.functionFieldAlgebra f.map_genericPoint_eq_of_isDominant
  letI : Algebra Z.functionField Y.functionField :=
    g.functionFieldAlgebra g.map_genericPoint_eq_of_isDominant
  letI : Algebra Z.functionField X.functionField :=
    (f ≫ g).functionFieldAlgebra (f ≫ g).map_genericPoint_eq_of_isDominant
  letI : IsScalarTower Z.functionField Y.functionField X.functionField :=
    functionFieldAlgebra_isScalarTower f g
      f.map_genericPoint_eq_of_isDominant g.map_genericPoint_eq_of_isDominant
      (f ≫ g).map_genericPoint_eq_of_isDominant
  letI : FiniteDimensional Y.functionField X.functionField :=
    (finiteFunctionFieldExtension_iff f).mp hf
  letI : FiniteDimensional Z.functionField Y.functionField :=
    (finiteFunctionFieldExtension_iff g).mp hg
  letI : FiniteDimensional Z.functionField X.functionField :=
    FiniteDimensional.trans Z.functionField Y.functionField X.functionField
  change Module.finrank Z.functionField X.functionField =
    Module.finrank Y.functionField X.functionField *
      Module.finrank Z.functionField Y.functionField
  simpa [Nat.mul_comm] using (Module.finrank_mul_finrank Z.functionField Y.functionField X.functionField).symm

end AlgebraicGeometry.Scheme.Hom
