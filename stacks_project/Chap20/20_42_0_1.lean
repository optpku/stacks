module

public import ReasLib.CategoryTheory.Monoidal.Closed.Braided
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.InternalHom.Triangulated
import StacksCheckRecall

/-!
# Tensor/internal-Hom adjunction on derived module categories

@stack 08DI
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

section

variable {X : RingedSpace.{u}}

/- The model-based statement of 08DI itself needs no closed structure or K-flat
localization witness for a monoidal owner. -/
@[stacks 08DI "actual total-derived tensor/sheaf-Hom equivalence"]
#check
  (RingedSite.Hom.ModuleDerived.Tensor.homEquiv X.sheaf :
    ∀ K L M : ModuleDerived X,
      (K ⟶ (ModuleDerived.InternalHom.targetFunctor X L).obj M) ≃
        (RingedSite.Hom.ModuleDerived.Tensor.obj X.sheaf K L ⟶ M))

variable [ModuleDerived.KFlat.HomotopyTensorDescends X]
variable [ModuleDerived.KFlat.TensorDescends X]
variable [ModuleDerived.KFlat.IsLocalization X]

/- The canonical tensor and the actual K-injective sheaf Hom, with no arbitrary
monoidal or closed structure in the source-facing statement. -/
@[stacks 08DI "actual derived tensor/internal-Hom equivalence"]
#check
  (ModuleDerived.InternalHom.actualTensorHomEquiv X :
    ∀ K L M : ModuleDerived X,
      (K ⊗ L ⟶ M) ≃ (K ⟶ (ModuleDerived.InternalHom.targetFunctor X L).obj M))

@[stacks 08DI "source-order inverse equivalence"]
#check
  (fun (K L M : ModuleDerived X) ↦
    (ModuleDerived.InternalHom.actualTensorHomEquiv X K L M).symm)

/- Compatibility with the original model-based tensor--Hom equivalence. -/
#check @ModuleDerived.InternalHom.actualTensorHomEquiv_total
#check @ModuleDerived.InternalHom.actualTensorIso

end

end AlgebraicGeometry.RingedSpace
