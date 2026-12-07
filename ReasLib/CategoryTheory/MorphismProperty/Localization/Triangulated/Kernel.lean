module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization

@[expose] public section

/-!
# Kernels of Triangulated Localizations

This leaf compares a triangulation-compatible morphism property with the cone-defined morphism
property associated to the kernel of its localization functor.
-/

universe v u

namespace CategoryTheory.MorphismProperty.Localization

open Limits ObjectProperty Pretriangulated

variable {C : Type u} [Category.{v} C]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (W : MorphismProperty C) [W.IsCompatibleWithTriangulation]

/-- Passing from a triangulation-compatible multiplicative system with both calculi of
fractions to the kernel of its localization and then taking the cone-defined property
produces its canonical saturation. Triangulation compatibility alone does not suffice. -/
@[stacks 05RL "saturation through a triangulated localization kernel"]
theorem kernel_trW_eq_saturation
    [W.HasLeftCalculusOfFractions] [W.HasRightCalculusOfFractions] :
    (Functor.kernel W.Q).trW = (MorphismProperty.saturation (C := C)) W := by
  exact Functor.kernel_trW_eq_inverseImage_isomorphisms W.Q

/-- a saturated triangulation-compatible morphism property is recovered from the
kernel of its localization. -/
@[stacks 05RL "fixed points of the triangulated localization kernel"]
theorem kernel_trW_eq_self [W.IsSaturatedMultiplicativeSystem] :
    (Functor.kernel W.Q).trW = W := by
  rw [kernel_trW_eq_saturation, IsSaturatedMultiplicativeSystem.saturation_eq]


end CategoryTheory.MorphismProperty.Localization
