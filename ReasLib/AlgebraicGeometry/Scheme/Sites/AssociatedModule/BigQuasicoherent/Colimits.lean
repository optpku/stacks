module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.BigQuasicoherent
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Colimits of quasicoherent modules on big standard sites

This module records the existence of colimits in the category of
quasicoherent module sheaves on a big standard site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.AssociatedModule.BigQuasicoherent

/-- Quasicoherent modules on a big standard site have colimits of any shape
for which colimits exist in the ambient category of sheaves of modules. -/
theorem hasColimitsOfShape (S : Scheme.{u}) (τ : StandardTopology)
    (J : Type v) [Category.{w} J]
    [HasColimitsOfShape J (SheafOfModules.{u} (bigStructureSheaf τ S))] :
    HasColimitsOfShape J
      (SheafOfModules.isQuasicoherent
        (bigStructureSheaf τ S)).FullSubcategory := by
  letI := closedUnderColimitsOfShape S τ J
  exact hasColimitsOfShape_of_closedUnderColimits J _

end AlgebraicGeometry.Scheme.AssociatedModule.BigQuasicoherent
