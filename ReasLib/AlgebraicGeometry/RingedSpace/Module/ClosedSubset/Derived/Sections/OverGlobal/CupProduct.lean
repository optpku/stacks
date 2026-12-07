module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinary cup products for derived sections over global scalars

This facade exposes the canonical global-sections cup product on the existing derived tensor
bifunctors.  It has no externally supplied `GlobalTensorModel` parameter.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

variable (X : RingedSpace.{u})
variable [ModuleDerived.KFlat.HomotopyTensorDescends X]
variable [ModuleDerived.KFlat.TensorDescends X]
variable [ModuleDerived.KFlat.IsLocalization X]
variable [ModuleDerived.Tensor.Has X]

/-- The canonical ordinary cup product on derived global sections. -/
@[stacks 0G76 "ordinary cup product on derived global sections"]
noncomputable abbrev canonicalGlobalCupProduct
    (K M : ModuleDerived X) :
    ModuleDerived.Tensor.globalSectionsObj X
        ((Module.Derived.GlobalSections.functor X).obj K)
        ((Module.Derived.GlobalSections.functor X).obj M) ⟶
      (Module.Derived.GlobalSections.functor X).obj
        ((ModuleDerived.Tensor.functor X).obj (K, M)) :=
  ModuleDerived.Tensor.globalSectionsCupProductApp X K M

/-- The facade map is the explicit K-flat-cell canonical map. -/
@[simp, stacks 0G76 "ordinary cup-product specification"]
theorem canonicalGlobalCupProduct_spec (K M : ModuleDerived X) :
    canonicalGlobalCupProduct X K M =
      ModuleDerived.Tensor.globalSectionsCupProductApp X K M := rfl

/-- Naturality in both derived-module variables. -/
@[reassoc, stacks 0G76 "naturality of ordinary cup product on derived global sections"]
theorem canonicalGlobalCupProduct_naturality
    {K K' M M' : ModuleDerived X} (f : K ⟶ K') (g : M ⟶ M') :
    ModuleDerived.Tensor.globalSectionsMap X
        ((Module.Derived.GlobalSections.functor X).map f)
        ((Module.Derived.GlobalSections.functor X).map g) ≫
        canonicalGlobalCupProduct X K' M' =
      canonicalGlobalCupProduct X K M ≫
        (Module.Derived.GlobalSections.functor X).map
          ((ModuleDerived.Tensor.functor X).map (Prod.mkHom f g)) := by
  exact ModuleDerived.Tensor.globalSectionsCupProductApp_naturality X f g

section Monoidal

variable [HomotopyCategory.Koszul.TensorDescends
  (C := ModuleCat (globalSectionsRing X))]
variable [HomotopyCategory.KFlat.TensorDescends
  (C := ModuleCat (globalSectionsRing X))]
variable [DerivedCategory.KFlat.IsLocalization
  (C := ModuleCat (globalSectionsRing X))]

/-- Ordinary cup product using the fixed K-flat monoidal derived tensors on both sides.
The scalar descent hypotheses specify the canonical localization, not an external model. -/
noncomputable abbrev canonicalMonoidalGlobalCupProduct (K M : ModuleDerived X) :
    ((Module.Derived.GlobalSections.functor X).obj K ⊗
      (Module.Derived.GlobalSections.functor X).obj M) ⟶
      (Module.Derived.GlobalSections.functor X).obj (K ⊗ M) :=
  ModuleDerived.Tensor.globalSectionsMonoidalCupProductApp X K M

/-- The canonical ordinary cup product is the tensorator of derived global sections. -/
@[simp]
theorem canonicalMonoidalGlobalCupProduct_spec (K M : ModuleDerived X) :
    canonicalMonoidalGlobalCupProduct X K M =
      Functor.LaxMonoidal.μ (Module.Derived.GlobalSections.functor X) K M := rfl

/-- Naturality in both arguments, for the monoidal tensor presentation. -/
@[reassoc]
theorem canonicalMonoidalGlobalCupProduct_naturality
    {K K' M M' : ModuleDerived X} (f : K ⟶ K') (g : M ⟶ M') :
    ((Module.Derived.GlobalSections.functor X).map f ⊗ₘ
      (Module.Derived.GlobalSections.functor X).map g) ≫
      canonicalMonoidalGlobalCupProduct X K' M' =
    canonicalMonoidalGlobalCupProduct X K M ≫
      (Module.Derived.GlobalSections.functor X).map (f ⊗ₘ g) :=
  ModuleDerived.Tensor.globalSectionsMonoidalCupProductApp_naturality X f g

end Monoidal

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal
