module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Tensor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open scoped RingedSpaceDerivedPullback RingedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X Y : RingedSpace.{u}}
variable (f : X ⟶ Y)

/-
Lemma 20.27.5 (0FP0): the single canonical bifunctorial comparison satisfies the full six-arrow
diagram, for all homotopy objects and hence for all cochain representatives `K` and `M`.
-/

variable (K M : CochainComplex (Modules Y) ℤ)

@[stacks 0FP0 "Lemma 20.27.5: pullback--tensor comparison on cochain representatives"]
#check ModuleDerived.Pullback.existsTensorIso_commSq f

#check @ModuleDerived.Pullback.existsTensorIso_commSq
#check ModuleDerived.Pullback.TensorDiagram.top f
  ((HomotopyCategory.quotient (Modules Y) (up ℤ)).obj K)
  ((HomotopyCategory.quotient (Modules Y) (up ℤ)).obj M)
#check @ModuleDerived.Pullback.TensorDiagram.upperRight
#check @ModuleDerived.Pullback.TensorDiagram.lowerLeft
#check @ModuleDerived.Pullback.TensorDiagram.bottom

end AlgebraicGeometry.RingedSpace

end
