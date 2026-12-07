module

public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import ReasLib.CategoryTheory.GradedObject.Instances
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits and tensor products of graded objects

The total tensor product of graded objects is assembled from coproducts of ambient tensor
products.  Cocontinuity of ambient tensoring therefore lifts to cocontinuity of graded tensoring.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v w w' z

namespace CategoryTheory.GradedObject.Monoidal

variable {C : Type u} [Category.{v} C] {I : Type z} [AddMonoid I]
variable [MonoidalCategory C]
variable [∀ (X Y : GradedObject I C), HasTensor X Y]
variable [∀ (X Y Z : GradedObject I C), HasGoodTensor₁₂Tensor X Y Z]
variable [∀ (X Y Z : GradedObject I C), HasGoodTensorTensor₂₃ X Y Z]
variable [DecidableEq I] [HasInitial C]
variable [∀ X, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X)]
variable [∀ X, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X)]
variable [∀ (X Y Z W : GradedObject I C), HasTensor₄ObjExt X Y Z W]

section Size

/-- Tensoring graded objects on the left preserves every colimit in a fixed universe range when
ambient tensoring does. The monoidal structure here is mathlib's convolution structure,
whose degree components are coproducts over pairs of degrees with the given sum. -/
@[stacks 0FFX "cocontinuity of the convolution tensor on graded objects", instance]
theorem tensorLeftPreservesColimitsOfSize
    [HasColimitsOfSize.{w', w} C]
    [∀ X : C, PreservesColimitsOfSize.{w', w} (MonoidalCategory.tensorLeft X)]
    (G : GradedObject I C) :
    PreservesColimitsOfSize.{w', w}
      (@MonoidalCategory.tensorLeft (GradedObject I C) _
        GradedObject.monoidalCategory G) := sorry

/-- Tensoring graded objects on the right preserves every colimit in a fixed universe range when
ambient tensoring does. The monoidal structure here is mathlib's convolution structure,
whose degree components are coproducts over pairs of degrees with the given sum. -/
@[stacks 0FFX "cocontinuity of the convolution tensor on graded objects", instance]
theorem tensorRightPreservesColimitsOfSize
    [HasColimitsOfSize.{w', w} C]
    [∀ X : C, PreservesColimitsOfSize.{w', w} (MonoidalCategory.tensorRight X)]
    (G : GradedObject I C) :
    PreservesColimitsOfSize.{w', w}
      (@MonoidalCategory.tensorRight (GradedObject I C) _
        GradedObject.monoidalCategory G) := sorry

end Size

end CategoryTheory.GradedObject.Monoidal

end
