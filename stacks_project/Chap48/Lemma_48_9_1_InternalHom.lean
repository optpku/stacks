module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.InternalHom

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

variable {X Z : RingedSpace.{u}} (i : Z ⟶ X)
variable (h_closed : Topology.IsClosedEmbedding i.hom.base)
variable [Sheaf.IsLocallySurjective (RingedSpace.Hom.commRingSheafPushforwardMap i)]

#check
  (RingedSpace.Hom.ModulePushforward.ClosedImmersion.adjunction i h_closed :
    RingedSpace.Hom.pushforward i ⊣
      RingedSpace.Hom.ModulePushforward.ClosedImmersion.homFromStructureSheaf i h_closed)

#check
  (RingedSpace.Hom.ModulePushforward.ClosedImmersion.homFromStructureSheaf_sections_bijOn
      i h_closed :
    ∀ (𝒥 : X.Modules) (U : TopologicalSpace.Opens X.carrier),
      Set.BijOn
        (((RingedSpace.Hom.ModulePushforward.ClosedImmersion.adjunction i h_closed).counit.app
          𝒥).val.app (op U))
        Set.univ
        {s | ∀ (W : TopologicalSpace.Opens X.carrier) (hWU : W ≤ U)
          (r : (RingedSpace.Hom.idealSheaf i).val.obj (op W)),
          ((RingedSpace.Hom.idealSheafι i).val.app (op W) r) •
            (show 𝒥.val.obj (op W) from 𝒥.val.map (homOfLE hWU).op s) = 0})
