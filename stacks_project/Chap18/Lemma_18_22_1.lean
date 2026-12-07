module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Morphism
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Localization
import StacksCheckRecall

/-!
# Lemma 18.22.1

Compatibility facade for localization of an arbitrary ringed-topos morphism at an arbitrary
sheaf.  The slice construction is owned generically by `LeftExactAdjunction.localization`; the
forgotten structure-sheaf map is owned by the ringed specialization in `ReasLib`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY w

namespace RingedToposLocalizationRecall

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (f : RingedSite.ToposHom X Y)
variable (G : Sheaf Y.siteTopology (Type w))

/- The actual inverse-image-specialized construction is a ringed-topos morphism, with its
structure map exposed by the facade. -/
@[stacks 04IF "ringed-topos localization"]
#check @RingedSite.ToposHom.localizedTopos

@[stacks 04IF "ringed-topos structure map"]
#check @RingedSite.ToposHom.localizedTopos_structureMap

/- Lemma 18.22.1 (04IF): the underlying localized morphism is the canonical localization of
`f⁻¹ ⊣ f_*` at `G`. -/
@[stacks 04IF "(topos morphism)"]
#check (CategoryTheory.LeftExactAdjunction.localization f.toTopos G :
  LeftExactAdjunction (Over (f.toTopos.inverseImage.obj G)) (Over G))

/- Lemma 18.22.1 (04IF): its inverse image sends an object over `G` by applying `f⁻¹` to
the structure map. -/
@[stacks 04IF "(inverse image)"]
#check (CategoryTheory.LeftExactAdjunction.localization_inverseImage_obj f.toTopos G :
  ∀ Z : Over G, (f.toTopos.localization G).inverseImage.obj Z =
    Over.mk (f.toTopos.inverseImage.map Z.hom))

/- Lemma 18.22.1 (04IF): localized direct image commutes with the slice-product structure
sheaf. -/
@[stacks 04IF "(direct image)"]
#check (CategoryTheory.LeftExactAdjunction.localization_pushforwardStarIso f.toTopos G :
  Over.star (f.toTopos.inverseImage.obj G) ⋙
      (f.toTopos.localization G).pushforward ≅
    f.toTopos.pushforward ⋙ Over.star G)

/- Lemma 18.22.1 (04IF): the localized forgotten structure-sheaf map is induced functorially
from `f.underlyingDirectImageMap`. -/
@[stacks 04IF "(structure map)"]
#check (RingedSite.ToposHom.localizedUnderlyingDirectImageMap f G :
  (Over.star G).obj (RingedSite.Hom.underlyingStructureSheaf Y) ⟶
    (f.toTopos.localization G).pushforward.obj
      ((Over.star (f.toTopos.inverseImage.obj G)).obj
        (RingedSite.Hom.underlyingStructureSheaf X)))

variable (g : RingedSite.Hom X Y) (V : Y.carrier)

/- Lemma 18.22.1 (04IF): in the representable case the site-level structure map is the canonical localization formula
from Lemma 18.20.1. -/
@[stacks 04IF "(representable)"]
#check (RingedSite.Hom.localization_structureSheafMap_eq g V :
  (g.localization V).structureSheafMap = RingedSite.Hom.localizationStructureSheafMap g V)

end RingedToposLocalizationRecall

namespace RingedToposLocalizationSquareRecall

open RingedSite.Localization.AtSheaf

universe u

variable {X Y : RingedSite.{u, u, u}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable (f : RingedSite.ToposHom X Y) (G : Sheaf Y.siteTopology (Type u))

/- The inverse-image parameter case of 04J8 gives the concrete ambient diagram of 04IF. -/
@[stacks 04IF "ambient ringed square"]
#check (f.relocalizedAmbientSquare (𝟙 (f.toTopos.inverseImage.obj G)) :
  RingedSite.ToposHom.CommSquare (site X.structureSheaf (f.toTopos.inverseImage.obj G))
    X (site Y.structureSheaf G) Y)

#check (f.relocalizedAmbientSquare (𝟙 (f.toTopos.inverseImage.obj G))).cell.hom
#check (f.relocalizedAmbientSquare (𝟙 (f.toTopos.inverseImage.obj G))).cell.inv

end RingedToposLocalizationSquareRecall
