module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Module

/-!
# Module lower shriek for simplicial total localization

Specialized names for total lower shriek and operator exactness remain available
for source consumers of the simplicial localization interface.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w z

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily (OverSite overTopology overSiteDiagram overSiteTotalTopology totalForget overMap)

variable {X : RingedSite.{u, v, w}}
variable (K : SimplicialObject (FormalCoproduct.{ι} X.carrier))
/-- The functor `a_! : Mod(O) ⥤ Mod(O_C)`, module lower shriek along `totalForget`.
It is left adjoint to restriction and is not generally exact. -/
abbrev moduleLowerShriek
    [h_total : (Cocontinuous.moduleInverseImage (totalForget K) X.structureSheaf :
      SheafOfModules.{z} X.structureSheaf ⥤ SheafOfModules.{z} (ringSheaf K)).IsRightAdjoint] :
    SheafOfModules.{z} (ringSheaf K) ⥤ SheafOfModules.{z} X.structureSheaf :=
  @Functor.leftAdjoint _ _ _ _
    (Cocontinuous.moduleInverseImage (totalForget K) X.structureSheaf) h_total

/-- The adjunction `a_! ⊣ a^*` of module lower shriek along `totalForget` with module
inverse image. -/
abbrev moduleLowerShriek_adjunction
    [h_total : (Cocontinuous.moduleInverseImage (totalForget K) X.structureSheaf :
      SheafOfModules.{z} X.structureSheaf ⥤ SheafOfModules.{z} (ringSheaf K)).IsRightAdjoint] :
    (moduleLowerShriek (h_total := h_total) K :
      SheafOfModules.{z} (ringSheaf K) ⥤ SheafOfModules.{z} X.structureSheaf) ⊣
      Cocontinuous.moduleInverseImage (totalForget K) X.structureSheaf :=
  @Adjunction.ofIsRightAdjoint _ _ _ _
    (Cocontinuous.moduleInverseImage (totalForget K) X.structureSheaf) h_total

end RingedSite.Localization.AtSimplicialSR
