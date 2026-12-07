module

public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Linear closed-dual comparison

Tensor-linearity is relative to the displayed scalar action on morphisms. Neither a
linear structure on the internal-Hom functor nor dualizability is needed to construct
the map. Right dualizability is used only for bijectivity.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

universe uR v u

namespace CategoryTheory.MonoidalClosed.Dual

variable (R : Type uR) [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
variable [MonoidalPreadditive C] [MonoidalLinear R C]

/-- Tensor-linearity makes the canonical comparison homogeneous for the given scalars. -/
theorem homComparison_smul (X M : C) (r : R) (s : 𝟙_ C ⟶ M ⊗ dual X) :
    homComparison X M (r • s) = r • homComparison X M s := by
  simp [homComparison, uncurry', uncurry_eq]

/-- The canonical tensor-dual comparison, with its given scalar action. -/
noncomputable def homComparisonLinearMap (X M : C) :
    (𝟙_ C ⟶ M ⊗ dual X) →ₗ[R] (X ⟶ M) where
  toFun := homComparison X M
  map_add' := homComparison_add X M
  map_smul' := homComparison_smul R X M

/-- Only bijectivity of the comparison requires right dualizability. -/
theorem homComparisonLinearMap_bijective (X M : C) (hX : IsRightDualizable X) :
    Function.Bijective (homComparisonLinearMap R X M) :=
  hX.homComparison_bijective M

end CategoryTheory.MonoidalClosed.Dual
