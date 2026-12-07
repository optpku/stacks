module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction
public import Mathlib.AlgebraicGeometry.FunctionField
import all ReasLib.AlgebraicGeometry.Scheme.FunctionField.Meromorphic

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]

/-- The canonical generic-stalk map is bijective: the meromorphic stalk localizes
`K(X)` at its nonzero elements, which are already units. -/
theorem functionFieldMeromorphicStalk_bijective :
    Function.Bijective (algebraMap X.functionField
      (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))) := by
  letI := meromorphicFunctionStalk_isLocalization X (genericPoint X)
  exact (IsLocalization.atUnits X.functionField
    (nonZeroDivisors X.functionField)
    (S := X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))
    (fun a ha ↦ isUnit_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))).bijective

/-- The inverse function of the canonical map to the generic meromorphic stalk is a left
inverse on the function field. -/
theorem functionFieldMeromorphicStalk_left_inv :
    Function.LeftInverse
      (Function.invFun (algebraMap X.functionField
        (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))))
      (algebraMap X.functionField
        (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))) :=
  Function.leftInverse_invFun (functionFieldMeromorphicStalk_bijective X).injective

/-- The inverse function of the canonical map to the generic meromorphic stalk is a right
inverse on that stalk. -/
theorem functionFieldMeromorphicStalk_right_inv :
    Function.RightInverse
      (Function.invFun (algebraMap X.functionField
        (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))))
      (algebraMap X.functionField
        (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))) :=
  Function.rightInverse_invFun (functionFieldMeromorphicStalk_bijective X).surjective

/-- The canonical ring equivalence from the function field to the generic meromorphic stalk
has the structure-sheaf algebra map as its forward map. -/
def functionFieldMeromorphicStalkEquiv :
    X.functionField ≃+*
      X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X) where
  toFun := algebraMap X.functionField
    (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))
  invFun := Function.invFun (algebraMap X.functionField
    (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X)))
  left_inv := functionFieldMeromorphicStalk_left_inv X
  right_inv := functionFieldMeromorphicStalk_right_inv X
  map_mul' := (algebraMap X.functionField
    (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))).map_mul
  map_add' := (algebraMap X.functionField
    (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))).map_add

end AlgebraicGeometry.Scheme
