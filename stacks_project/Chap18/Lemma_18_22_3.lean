module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square
import StacksCheckRecall

/-!
# Lemma 18.22.3

Compatibility facade for a localized morphism defined by a map `F ⟶ f⁻¹G` and for its
functorial base-change square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY w

namespace RingedToposRelocalizationRecall

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (f : RingedSite.ToposHom X Y)
variable {G G' : Sheaf Y.siteTopology (Type w)}
variable {F F' : Sheaf X.siteTopology (Type w)}

variable (s : F ⟶ f.toTopos.inverseImage.obj G)

/- Lemma 18.22.3 (1) (04J8): the ambient comparison and its ring compatibility are
the explicit data used by the concrete square below. -/
@[stacks 04J8 "(1), ambient comparison"]
#check RingedSite.ToposHom.localizedAmbientIso f s

@[stacks 04J8 "(1), ambient structure compatibility"]
#check RingedSite.ToposHom.localizedAmbientIso_structure f s

@[stacks 04J8 "(1), ambient ring comparison"]
#check RingedSite.ToposHom.localizedAmbientRingIso f s

@[stacks 04J8 "(1), ambient ring compatibility"]
#check RingedSite.ToposHom.localizedAmbientRingIso_structure f s

/- Lemma 18.22.3 (1) (04J8): the inverse image of the morphism defined by
`s : F ⟶ f⁻¹G` is localized inverse image followed by pullback along `s`. -/
@[stacks 04J8 "(1), inverse image"]
#check (CategoryTheory.Functor.comp (f.toTopos.localization G).inverseImage
    (Over.pullback s) : Over G ⥤ Over F)

/- Lemma 18.22.3 (1) (04J8): the corresponding inverse-image-form map on forgotten structure
sheaves. -/
@[stacks 04J8 "(1), structure map"]
#check (RingedSite.ToposHom.localizedUnderlyingInverseImageMap f s :
  ((f.toTopos.localization G).inverseImage ⋙ Over.pullback s).obj
      ((Over.star G).obj (RingedSite.Hom.underlyingStructureSheaf Y)) ⟶
    (Over.star F).obj (RingedSite.Hom.underlyingStructureSheaf X))

/- Lemma 18.22.3 (1) (04J8): the canonical inverse image also acts on the structure
ring, with an actual morphism of internal rings in the slice topos. -/
@[stacks 04J8 "(1), ring structure map"]
#check RingedSite.ToposHom.localizedStructureMap f s

#check RingedSite.ToposHom.localizedStructureMap_hom f s

/- The invertible ambient comparison lifts canonically to internal rings. -/
@[stacks 04J8 "(1), ambient ring comparison"]
#check RingedSite.ToposHom.localizedAmbientRingIso f s

@[stacks 04J8 "(1), ambient ring compatibility"]
#check RingedSite.ToposHom.localizedAmbientRingIso_structure f s

variable (b : G' ⟶ G) (a : F' ⟶ F)
variable (s' : F' ⟶ f.toTopos.inverseImage.obj G')
variable (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s)

/- Lemma 18.22.3 (2) (04J8): a commuting square of localization parameters induces the
canonical base-change isomorphism of inverse-image functors. -/
@[stacks 04J8 "(2), inverse image"]
#check (CategoryTheory.LeftExactAdjunction.Localization.inverseImageBaseChangeIso
    f.toTopos b a s s' h :
  Over.pullback b ⋙ (f.toTopos.localization G').inverseImage ⋙ Over.pullback s' ≅
    (f.toTopos.localization G).inverseImage ⋙ Over.pullback s ⋙ Over.pullback a)


/- Lemma 18.22.3 (2) (04J8): the base-change comparison respects the localized structure maps. -/
@[stacks 04J8 "(2), structure map"]
#check (RingedSite.ToposHom.localizedUnderlyingInverseImageMap_commSq f b a s s' h :
  CommSq
    ((LeftExactAdjunction.Localization.inverseImageBaseChangeIso
        f.toTopos b a s s' h).hom.app
      ((Over.star G).obj (RingedSite.Hom.underlyingStructureSheaf Y)))
    (((f.toTopos.localization G').inverseImage ⋙ Over.pullback s').map
        (((Over.starPullbackIsoStar b).app (RingedSite.Hom.underlyingStructureSheaf Y)).hom) ≫
      f.localizedUnderlyingInverseImageMap s')
    ((Over.pullback a).map (f.localizedUnderlyingInverseImageMap s) ≫
      ((Over.starPullbackIsoStar a).app (RingedSite.Hom.underlyingStructureSheaf X)).hom)
    (𝟙 ((Over.star F').obj (RingedSite.Hom.underlyingStructureSheaf X))))


/- Lemma 18.22.3 (2) (04J8): both directions of the base-change comparison preserve
internal-ring operations. -/
@[stacks 04J8 "(2), ring comparison"]
#check RingedSite.ToposHom.localizedBaseChangeRingIso f b a s s' h

#check (RingedSite.ToposHom.localizedBaseChangeRingIso f b a s s' h).hom
#check (RingedSite.ToposHom.localizedBaseChangeRingIso f b a s s' h).inv

@[stacks 04J8 "(2), ring compatibility"]
#check RingedSite.ToposHom.localizedStructureMap_commSq f b a s s' h


end RingedToposRelocalizationRecall

namespace RingedToposRelocalizationPresentationRecall

open RingedSite.Localization.AtSheaf

universe u

variable {X Y : RingedSite.{u, u, u}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable (f : RingedSite.ToposHom X Y)
variable {F : Sheaf X.siteTopology (Type u)} {G : Sheaf Y.siteTopology (Type u)}
variable (s : F ⟶ f.toTopos.inverseImage.obj G)

/- In the usual common universe every required Kan extension exists. This is the actual
ringed morphism of 04J8 between the category-of-elements presentations. -/
@[stacks 04J8 "(1), presented ringed-topos morphism"]
#check (f.relocalizedTopos s : RingedSite.ToposHom (site X.structureSheaf F) (site Y.structureSheaf G))

@[stacks 04J8 "(1), geometric computation"]
#check f.relocalizedTopos_toTopos s

@[stacks 04J8 "(1), structure-ring computation"]
#check f.relocalizedTopos_structureMap s

#check f.relocalizedTopos_inverseImageIso s

/- 04J8 (1): the four specified edges and both directions of the ringed comparison. -/
@[stacks 04J8 "(1), ambient ringed square"]
#check (f.relocalizedAmbientSquare s :
  RingedSite.ToposHom.CommSquare (site X.structureSheaf F) X (site Y.structureSheaf G) Y)

#check f.relocalizedAmbientSquare_upper s
#check f.relocalizedAmbientSquare_left s
#check f.relocalizedAmbientSquare_right s
#check f.relocalizedAmbientSquare_lower s
#check (f.relocalizedAmbientSquare s).cell.hom
#check (f.relocalizedAmbientSquare s).cell.inv
#check (f.relocalizedAmbientSquare s).cell.comm
#check (f.relocalizedAmbientSquare s).cell.inv_comm

variable {G' : Sheaf Y.siteTopology (Type u)} {F' : Sheaf X.siteTopology (Type u)}
variable (b : G' ⟶ G) (a : F' ⟶ F)
variable (s' : F' ⟶ f.toTopos.inverseImage.obj G')
variable (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s)

/- 04J8 (2): the horizontal edges are relocalization along `a` and `b`, while `h` is
retained in the type and in the specified base-change comparison. -/
@[stacks 04J8 "(2), relocalization ringed square"]
#check (f.relocalizedBaseChangeSquare b a s s' h :
  RingedSite.ToposHom.CommSquare (site X.structureSheaf F') (site X.structureSheaf F)
    (site Y.structureSheaf G') (site Y.structureSheaf G))

#check f.relocalizedBaseChangeSquare_upper b a s s' h
#check f.relocalizedBaseChangeSquare_left b a s s' h
#check f.relocalizedBaseChangeSquare_right b a s s' h
#check f.relocalizedBaseChangeSquare_lower b a s s' h
#check (f.relocalizedBaseChangeSquare b a s s' h).cell.hom
#check (f.relocalizedBaseChangeSquare b a s s' h).cell.inv
#check (f.relocalizedBaseChangeSquare b a s s' h).cell.comm
#check (f.relocalizedBaseChangeSquare b a s s' h).cell.inv_comm

/- The inverse-image special case returns a ringed morphism as well. -/
@[stacks 04IF "presented ringed-topos morphism"]
#check (f.localizedTopos G :
  RingedSite.ToposHom (site X.structureSheaf (f.toTopos.inverseImage.obj G)) (site Y.structureSheaf G))

#check f.localizedTopos_toTopos G
#check f.localizedTopos_structureMap G
#check f.localizedTopos_inverseImageIso G

end RingedToposRelocalizationPresentationRecall
