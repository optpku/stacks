module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Exact
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-injective complexes on localized ringed sites

Restriction to the localization of a ringed site is the right adjoint of exact extension by zero,
so its termwise action preserves K-injective cochain complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open SheafOfModules.RingedSite

noncomputable section

universe u v w z

namespace RingedSite.Hom

variable (X : RingedSite.{u, v, w}) (U : X.carrier) [UnivLE.{max u v, z}]
variable [SheafOfModules.Localization.HasLowerShriek.{z} X.structureSheaf]

/-- Restriction to a localized ringed site preserves K-injective cochain complexes. -/
@[stacks 08FI "localized restriction preserves K-injectives", instance]
theorem localizedRestrictionComplex_isKInjective
    (I : CochainComplex (ModuleCat.{z} X) ℤ)
    [I.IsKInjective] :
    CochainComplex.IsKInjective
      ((localizedRestrictionComplex.{z} X U).obj I) := by
  -- Use the adjunction of the `HasLowerShriek` hypothesis: the global presheaf-pullback instance
  -- `restrictionIsRightAdjoint` is universe-generic and leaves the module universe unsolved here.
  haveI : (SheafOfModules.Localization.restriction X.structureSheaf U :
      SheafOfModules.{z} X.structureSheaf ⥤ SheafOfModules.{z} (X.structureSheaf.over U)).IsRightAdjoint :=
    SheafOfModules.Localization.HasLowerShriek.isRightAdjoint (R := X.structureSheaf) U
  exact CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
    (SheafOfModules.Localization.lowerShriekRestrictionAdj X.structureSheaf U)
    (SheafOfModules.Localization.lowerShriek.exactOfIsRightAdjoint X.structureSheaf U)

end RingedSite.Hom
