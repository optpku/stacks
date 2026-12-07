module

import ReasLib.AlgebraicGeometry.RingedSite.Basic

open CategoryTheory

variable {X Y : RingedSite}
variable (F : X ⥤ Y)
variable (hF : IsMorphismOfSites X.siteTopology Y.siteTopology F)
variable (φ : X.structureSheaf ⟶
  (RingedSiteMap.pushforward F hF).obj Y.structureSheaf)

example : RingedSite.Hom Y X := by
  exact { base := F, isMorphismOfSites := hF, structureSheafMap := φ }

-- The reverse ringed-site map needs its own base functor and structure-sheaf map.
variable (G : Y ⥤ X)
variable (hG : IsMorphismOfSites Y.siteTopology X.siteTopology G)
variable (ψ : Y.structureSheaf ⟶
  (RingedSiteMap.pushforward G hG).obj X.structureSheaf)

example : RingedSite.Hom X Y := by
  -- Preserve the orientation probe: F cannot serve as the reverse base functor.
  fail_if_success
    exact { base := F, isMorphismOfSites := hF, structureSheafMap := φ }
  exact { base := G, isMorphismOfSites := hG, structureSheafMap := ψ }
