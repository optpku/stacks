module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Functoriality

/-!
# Spaces-étale morphisms of ringed sites

A morphism of algebraic spaces induces a morphism of spaces-étale ringed sites
`(f_spaces,étale, f^♯)` with base functor `spacesEtalePullback f`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open RingedSite.ToposHom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The small étale inclusion is locally full on the spaces-étale topology. -/
instance smallEtaleInclusion_isLocallyFull (X : AlgebraicSpace S) :
    (smallEtaleToSpaces X).IsLocallyFull (spacesEtaleTopology X) :=
  sorry

/-- The functor-of-points projections of the categorical fibre product agree over the base. -/
private theorem spacesEtalePullbackInclusionSpaceIsoHom_w (f : X ⟶ Y)
    (U : smallEtaleSite Y) :
    (pullback.snd U.hom f : (pullback U.hom f).functorOfPoints ⟶ X.functorOfPoints) ≫
        homFunctor f =
      (pullback.fst U.hom f :
        (pullback U.hom f).functorOfPoints ⟶ (ofOver U.left).functorOfPoints) ≫
        homFunctor U.hom := by
  exact (pullback.condition (f := U.hom) (g := f)).symm

/-- The comparison map from the categorical fibre product `V ×_Y X` to the
functor-of-points fibre product used by `etaleBaseChange`. -/
def spacesEtalePullbackInclusionSpaceIsoHom (f : X ⟶ Y) (U : smallEtaleSite Y) :
    pullback U.hom f ⟶ etaleBaseChangeSpace f U :=
  let fstFun : (pullback U.hom f).functorOfPoints ⟶
      (ofOver U.left).functorOfPoints :=
    pullback.fst U.hom f
  let sndFun : (pullback U.hom f).functorOfPoints ⟶ X.functorOfPoints :=
    pullback.snd U.hom f
  pullback.lift sndFun fstFun (by exact spacesEtalePullbackInclusionSpaceIsoHom_w f U)

/-- The projections of the functor-of-points fibre product agree over the base. -/
private theorem spacesEtalePullbackInclusionSpaceIso_inv_w (f : X ⟶ Y)
    (U : smallEtaleSite Y) :
    etaleBaseChangeSnd f U ≫ U.hom = etaleBaseChangeHom f U ≫ f :=
  sorry

/-- The forward comparison followed by the inverse comparison is the identity. -/
private theorem spacesEtalePullbackInclusionSpaceIso_hom_inv_id (f : X ⟶ Y)
    (U : smallEtaleSite Y) :
    spacesEtalePullbackInclusionSpaceIsoHom f U ≫
        (pullback.lift (etaleBaseChangeSnd f U) (etaleBaseChangeHom f U)
          (spacesEtalePullbackInclusionSpaceIso_inv_w f U) :
          etaleBaseChangeSpace f U ⟶ pullback U.hom f) = 𝟙 _ :=
  sorry

/-- The inverse comparison followed by the forward comparison is the identity. -/
private theorem spacesEtalePullbackInclusionSpaceIso_inv_hom_id (f : X ⟶ Y)
    (U : smallEtaleSite Y) :
    (pullback.lift (etaleBaseChangeSnd f U) (etaleBaseChangeHom f U)
        (spacesEtalePullbackInclusionSpaceIso_inv_w f U) :
        etaleBaseChangeSpace f U ⟶ pullback U.hom f) ≫
      spacesEtalePullbackInclusionSpaceIsoHom f U = 𝟙 _ :=
  sorry

/-- The fibre product `V ×_Y X` computed in `AlgebraicSpace S` is isomorphic to the
functor-of-points fibre product used by `etaleBaseChange`. -/
def spacesEtalePullbackInclusionSpaceIso (f : X ⟶ Y) (U : smallEtaleSite Y) :
    pullback U.hom f ≅ etaleBaseChangeSpace f U where
  hom := spacesEtalePullbackInclusionSpaceIsoHom f U
  inv := pullback.lift (etaleBaseChangeSnd f U) (etaleBaseChangeHom f U)
    (by exact spacesEtalePullbackInclusionSpaceIso_inv_w f U)
  hom_inv_id := by exact spacesEtalePullbackInclusionSpaceIso_hom_inv_id f U
  inv_hom_id := by exact spacesEtalePullbackInclusionSpaceIso_inv_hom_id f U

/-- The composite `smallEtaleToSpaces Y ⋙ spacesEtalePullback f` is continuous. -/
instance smallEtaleInclusion_comp_spacesEtalePullback_isContinuous (f : X ⟶ Y) :
    (smallEtaleToSpaces Y ⋙ spacesEtalePullback f).IsContinuous
      (smallEtaleTopology Y) (spacesEtaleTopology X) :=
  Functor.isContinuous_comp (smallEtaleToSpaces Y) (spacesEtalePullback f)
    (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)

/-- The fibre-product comparison commutes with the structure morphisms to the source. -/
private theorem smallEtaleInclusion_comp_spacesEtalePullback_app_w (f : X ⟶ Y)
    (U : smallEtaleSite Y) :
    (spacesEtalePullbackInclusionSpaceIso f U).hom ≫ ((etaleBaseChange f).obj U).hom =
      ((smallEtaleToSpaces Y ⋙ spacesEtalePullback f).obj U).hom :=
  sorry

/-- The fibre-product comparisons commute with morphisms of étale schemes. -/
private theorem smallEtaleInclusion_comp_spacesEtalePullback_naturality (f : X ⟶ Y)
    {U V : smallEtaleSite Y} (h : U ⟶ V) :
    (smallEtaleToSpaces Y ⋙ spacesEtalePullback f).map h ≫
        (MorphismProperty.Over.isoMk (spacesEtalePullbackInclusionSpaceIso f V)
          (smallEtaleInclusion_comp_spacesEtalePullback_app_w f V) :
          (smallEtaleToSpaces Y ⋙ spacesEtalePullback f).obj V ≅
            (etaleBaseChange f).obj V).hom =
      (MorphismProperty.Over.isoMk (spacesEtalePullbackInclusionSpaceIso f U)
          (smallEtaleInclusion_comp_spacesEtalePullback_app_w f U) :
          (smallEtaleToSpaces Y ⋙ spacesEtalePullback f).obj U ≅
            (etaleBaseChange f).obj U).hom ≫
        (etaleBaseChange f).map h :=
  sorry

/-- Pullback of a scheme étale over `Y` along `f` agrees, as an object of `X_spaces,étale`,
with `etaleBaseChange`. -/
def smallEtaleInclusion_comp_spacesEtalePullback (f : X ⟶ Y) :
    smallEtaleToSpaces Y ⋙ spacesEtalePullback f ≅ etaleBaseChange f :=
  NatIso.ofComponents
    (fun U ↦ MorphismProperty.Over.isoMk (spacesEtalePullbackInclusionSpaceIso f U)
      (by exact smallEtaleInclusion_comp_spacesEtalePullback_app_w f U))
    (fun h ↦ by exact smallEtaleInclusion_comp_spacesEtalePullback_naturality f h)

/-- On objects, `smallEtaleInclusion_comp_spacesEtalePullback` is
`spacesEtalePullbackInclusionSpaceIso`. -/
theorem smallEtaleInclusion_comp_spacesEtalePullback_app_left (f : X ⟶ Y)
    (U : smallEtaleSite Y) :
    ((smallEtaleInclusion_comp_spacesEtalePullback f).hom.app U).left =
      (spacesEtalePullbackInclusionSpaceIso f U).hom :=
  rfl

/-- Inverse image on spaces-étale sheaves transported through the small étale sites. -/
def spacesEtaleTypeInverseImage (f : X ⟶ Y) :
    Sheaf (spacesEtaleTopology Y) (Type u) ⥤ Sheaf (spacesEtaleTopology X) (Type u) :=
  EtaleTopos.restriction Y ⋙ EtaleTopos.inverseImage f ⋙ EtaleTopos.extension X

/-- The transported small étale direct image agrees with spaces-étale restriction. -/
def spacesEtaleTypePushforwardComparison (f : X ⟶ Y) :
    (EtaleTopos.restriction X ⋙ EtaleTopos.directImage f) ⋙ EtaleTopos.extension Y ≅
      (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Y) (spacesEtaleTopology X) :=
  Functor.isoWhiskerRight
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (EtaleTopos.restrictionExtensionIso X).symm _ ≪≫
      Functor.leftUnitor _ ≪≫
      (Functor.sheafPushforwardContinuousComp'
        (smallEtaleInclusion_comp_spacesEtalePullback f) (Type u)
        (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)).symm)
    (EtaleTopos.extension Y) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (EtaleTopos.restrictionExtensionIso Y).symm ≪≫
    Functor.rightUnitor _

/-- The spaces-étale inverse image and restriction form the transported étale adjunction. -/
def spacesEtaleTypeAdjunction (f : X ⟶ Y) :
    spacesEtaleTypeInverseImage f ⊣
      (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Y) (spacesEtaleTopology X) :=
  ((EtaleTopos.siteEquivalence Y).toAdjunction.comp
    ((EtaleTopos.adjunction f).comp
      (EtaleTopos.siteEquivalence X).symm.toAdjunction)).ofNatIsoRight
    (spacesEtaleTypePushforwardComparison f)

/-- Continuous spaces-étale restriction is a right adjoint. -/
instance spacesEtalePullback_sheafPushforwardContinuous_type_isRightAdjoint (f : X ⟶ Y) :
    ((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
      (spacesEtaleTopology Y) (spacesEtaleTopology X)).IsRightAdjoint :=
  (spacesEtaleTypeAdjunction f).isRightAdjoint

/-- The transported spaces-étale inverse image preserves finite limits. -/
instance spacesEtaleTypeInverseImage_preservesFiniteLimits (f : X ⟶ Y) :
    PreservesFiniteLimits (spacesEtaleTypeInverseImage f) := by
  change PreservesFiniteLimits
    ((EtaleTopos.siteEquivalence Y).functor ⋙ EtaleTopos.inverseImage f ⋙
      (EtaleTopos.siteEquivalence X).inverse)
  infer_instance

/-- The small-étale structure map of `f`, transported along
`smallEtaleToSpaces Y ⋙ spacesEtalePullback f ≅ etaleBaseChange f` to a map
`𝒪_Y^{small} ⟶ i_Y^* (f_spaces,étale)_* 𝒪_X`. -/
def spacesStructureSheafMapSmall (f : X ⟶ Y) :
    structureSheaf Y ⟶
      ((smallEtaleToSpaces Y).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology Y) (spacesEtaleTopology Y)).obj
        (((spacesEtalePullback f).sheafPushforwardContinuous RingCat.{u}
            (spacesEtaleTopology Y) (spacesEtaleTopology X)).obj
          (spacesStructureSheaf X)) :=
  EtaleRingedTopos.ringExtensionStructureMap f ≫
    (Functor.sheafPushforwardContinuousComp'
        (smallEtaleInclusion_comp_spacesEtalePullback f) RingCat.{u}
        (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)).inv.app
      (spacesStructureSheaf X)

/-- The direct-image structure-sheaf map `𝒪_Y ⟶ (f_spaces,étale)_* 𝒪_X` on spaces-étale
sites, obtained as the cover-dense extension of the small-étale map `f^♯` along
`smallEtaleInclusion`. -/
def spacesStructureSheafMap (f : X ⟶ Y) :
    spacesStructureSheaf Y ⟶
      ((spacesEtalePullback f).sheafPushforwardContinuous RingCat.{u}
        (spacesEtaleTopology Y) (spacesEtaleTopology X)).obj
        (spacesStructureSheaf X) :=
  InducedCategory.homMk
    (Functor.IsCoverDense.sheafHom
      (((EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y)).hom ≫
        (spacesStructureSheafMapSmall f).hom))

/-- Restriction of `spacesStructureSheafMap` along `smallEtaleToSpaces Y` recovers
`spacesStructureSheafMapSmall`. -/
theorem spacesStructureSheafMapSmall_spec (f : X ⟶ Y) :
    (EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y) ≫
      spacesStructureSheafMapSmall f =
    ((smallEtaleToSpaces Y).sheafPushforwardContinuous RingCat.{u}
          (smallEtaleTopology Y) (spacesEtaleTopology Y)).map
        (spacesStructureSheafMap f) := by
  apply Sheaf.hom_ext
  exact (Functor.IsCoverDense.sheafHom_restrict_eq (G := smallEtaleToSpaces Y)
    (((EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y)).hom ≫
      (spacesStructureSheafMapSmall f).hom)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem spacesStructureSheafMapSmall_forget (f : X ⟶ Y) :
    (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        (spacesStructureSheafMapSmall f) ≫
      (EtaleTopos.restriction Y).map
        (((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
          (spacesEtaleTopology Y) (spacesEtaleTopology X)).map
            ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X))) =
      EtaleRingedTopos.structureUnderlying f ≫
        (EtaleTopos.directImageRestrictionIso f).hom.app (EtaleRingedTopos.structureTypes X) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  let a := (smallEtaleInclusion_comp_spacesEtalePullback f).hom.app V.unop
  have hn := ((EtaleAdditive.ringExtensionForgetIso X).hom.app
    (structureSheaf X)).hom.naturality a.op
  have hs := congrArg (fun k ↦ k.hom.app V)
    (EtaleRingedTopos.ringExtensionStructureMap_forget f)
  change (forget RingCat.{u}).map
      ((EtaleRingedTopos.ringExtensionStructureMap f).hom.app V) ≫
      ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X)).hom.app
        (op ((etaleBaseChange f).obj V.unop)) =
      (EtaleRingedTopos.structureUnderlying f).hom.app V at hs
  change ((forget RingCat.{u}).map
      ((EtaleRingedTopos.ringExtensionStructureMap f).hom.app V) ≫
    (forget RingCat.{u}).map ((spacesStructureSheaf X).obj.map a.op)) ≫
      ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X)).hom.app _ = _
  erw [Category.assoc, hn, ← Category.assoc, hs]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The actual spaces structure map is the extension of the small geometric structure map. -/
theorem spacesStructureSheafMap_extension (f : X ⟶ Y) :
    (EtaleTopos.extension Y).map (EtaleRingedTopos.structureUnderlying f) ≫
        (EtaleTopos.directImageExtensionIso f).hom.app (EtaleRingedTopos.structureTypes X) =
      (EtaleAdditive.ringExtensionForgetIso Y).inv.app (structureSheaf Y) ≫
        (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
          (spacesStructureSheafMap f) ≫
        ((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
          (spacesEtaleTopology Y) (spacesEtaleTopology X)).map
            ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X)) := by
  let R := EtaleTopos.restriction Y
  let c := (EtaleAdditive.ringExtensionForgetIso Y).app (structureSheaf Y)
  let k := (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
    ((EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y))
  have hk : R.map c.hom ≫ (EtaleTopos.extensionRestrictionIso Y).hom.app
      (EtaleRingedTopos.structureTypes Y) = k :=
    EtaleRingedTopos.ringExtensionForgetIso_restriction Y (structureSheaf Y)
  have hs := congrArg ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map)
    (spacesStructureSheafMapSmall_spec f)
  change k ≫ (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
    (spacesStructureSheafMapSmall f) =
      R.map ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
        (spacesStructureSheafMap f)) at hs
  letI : R.Faithful := (EtaleTopos.siteEquivalence Y).faithful_functor
  haveI : IsIso c.hom := c.isIso_hom
  apply R.map_injective
  apply (cancel_epi (R.map c.hom)).1
  simp only [R.map_comp, Category.assoc]
  erw [EtaleTopos.directImageExtensionIso_hom_restriction f (EtaleRingedTopos.structureTypes X)]
  have hn := (EtaleTopos.extensionRestrictionIso Y).hom.naturality
    (EtaleRingedTopos.structureUnderlying f)
  erw [reassoc_of% hn, reassoc_of% hk]
  have hi : R.map c.hom ≫ R.map c.inv = 𝟙 _ := by
    erw [← R.map_comp, c.hom_inv_id, R.map_id]
  erw [reassoc_of% hi, ← hs, Category.assoc,
    spacesStructureSheafMapSmall_forget f]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Successive actual spaces structure maps compose through the fixed pullback associator. -/
theorem spacesStructureSheafMap_comp_underlying {Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (sheafCompose (spacesEtaleTopology Z) (forget RingCat.{u})).map
        (spacesStructureSheafMap g) ≫
      ((spacesEtalePullback g).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Z) (spacesEtaleTopology Y)).map
          ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
            (spacesStructureSheafMap f)) ≫
      (EtaleTopos.spacesDirectImageCompIso f g).hom.app
        ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj
          (spacesStructureSheaf X)) =
      (sheafCompose (spacesEtaleTopology Z) (forget RingCat.{u})).map
        (spacesStructureSheafMap (f ≫ g)) := by
  let F := (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology Y) (spacesEtaleTopology X)
  let G := (spacesEtalePullback g).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology Z) (spacesEtaleTopology Y)
  let H := (spacesEtalePullback (f ≫ g)).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology Z) (spacesEtaleTopology X)
  let cX := (EtaleAdditive.ringExtensionForgetIso X).app (structureSheaf X)
  let cY := (EtaleAdditive.ringExtensionForgetIso Y).app (structureSheaf Y)
  let cZ := (EtaleAdditive.ringExtensionForgetIso Z).app (structureSheaf Z)
  let tf := (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
    (spacesStructureSheafMap f)
  let tg := (sheafCompose (spacesEtaleTopology Z) (forget RingCat.{u})).map
    (spacesStructureSheafMap g)
  let th := (sheafCompose (spacesEtaleTopology Z) (forget RingCat.{u})).map
    (spacesStructureSheafMap (f ≫ g))
  let e := EtaleTopos.spacesDirectImageCompIso f g
  let sf := EtaleRingedTopos.structureUnderlying f
  let sg := EtaleRingedTopos.structureUnderlying g
  let Ef := (EtaleTopos.directImageExtensionIso f).hom.app
    (EtaleRingedTopos.structureTypes X)
  let Eg := (EtaleTopos.directImageExtensionIso g).hom
  have hf : cY.inv ≫ tf ≫ F.map cX.hom = (EtaleTopos.extension Y).map sf ≫ Ef :=
    (spacesStructureSheafMap_extension f).symm
  have hg : cZ.inv ≫ tg ≫ G.map cY.hom =
      (EtaleTopos.extension Z).map sg ≫ Eg.app (EtaleRingedTopos.structureTypes Y) :=
    (spacesStructureSheafMap_extension g).symm
  haveI : IsIso cZ.inv := cZ.isIso_inv
  haveI : IsIso cX.hom := cX.isIso_hom
  apply (cancel_epi cZ.inv).1
  apply (cancel_mono (H.map cX.hom)).1
  change (cZ.inv ≫ (tg ≫ G.map tf ≫ e.hom.app ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj (spacesStructureSheaf X)))) ≫ H.map cX.hom =
    (cZ.inv ≫ th) ≫ H.map cX.hom
  calc
    _ = (cZ.inv ≫ tg ≫ G.map cY.hom) ≫
        G.map (cY.inv ≫ tf ≫ F.map cX.hom) ≫ e.hom.app ((EtaleTopos.extension X).obj (EtaleRingedTopos.structureTypes X)) := by
      rw [G.map_comp, G.map_comp]
      simp only [Category.assoc]
      erw [← reassoc_of% (G.map_comp cY.hom cY.inv), cY.hom_inv_id,
        G.map_id, Category.id_comp]
      exact congrArg (fun k ↦ cZ.inv ≫ tg ≫ G.map tf ≫ k)
        (e.hom.naturality cX.hom).symm
    _ = (EtaleTopos.extension Z).map sg ≫ Eg.app (EtaleRingedTopos.structureTypes Y) ≫
        G.map ((EtaleTopos.extension Y).map sf ≫ Ef) ≫ e.hom.app ((EtaleTopos.extension X).obj (EtaleRingedTopos.structureTypes X)) := by
      rw [hf, hg, Category.assoc]
      all_goals rfl
    _ = (EtaleTopos.extension Z).map sg ≫
        (EtaleTopos.extension Z).map ((EtaleTopos.directImage g).map sf) ≫
        Eg.app ((EtaleTopos.directImage f).obj (EtaleRingedTopos.structureTypes X)) ≫
        G.map Ef ≫ e.hom.app ((EtaleTopos.extension X).obj (EtaleRingedTopos.structureTypes X)) := by
      erw [G.map_comp]
      erw [Category.assoc (G.map ((EtaleTopos.extension Y).map sf)) (G.map Ef)
        (e.hom.app ((EtaleTopos.extension X).obj (EtaleRingedTopos.structureTypes X)))]
      erw [← reassoc_of% (Eg.naturality sf)]
      all_goals rfl
    _ = (EtaleTopos.extension Z).map
        (sg ≫ (EtaleTopos.directImage g).map sf ≫
          (EtaleTopos.directImageCompIso f g).hom.app (EtaleRingedTopos.structureTypes X)) ≫
        (EtaleTopos.directImageExtensionIso (f ≫ g)).hom.app
          (EtaleRingedTopos.structureTypes X) := by
      erw [EtaleTopos.directImageExtensionIso_comp f g (EtaleRingedTopos.structureTypes X)]
      simp only [(EtaleTopos.extension Z).map_comp, Category.assoc]
      all_goals rfl
    _ = (EtaleTopos.extension Z).map (EtaleRingedTopos.structureUnderlying (f ≫ g)) ≫
        (EtaleTopos.directImageExtensionIso (f ≫ g)).hom.app
          (EtaleRingedTopos.structureTypes X) := by
      erw [EtaleTopos.structureUnderlying_comp_directImageCompIso f g]
      all_goals rfl
    _ = _ := by
      have hfg : (EtaleTopos.extension Z).map
          (EtaleRingedTopos.structureUnderlying (f ≫ g)) ≫
          (EtaleTopos.directImageExtensionIso (f ≫ g)).hom.app
            (EtaleRingedTopos.structureTypes X) = cZ.inv ≫ th ≫ H.map cX.hom :=
        spacesStructureSheafMap_extension (f ≫ g)
      exact hfg.trans (Category.assoc cZ.inv th (H.map cX.hom)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The restricted spaces structure map, expressed on the base-change
site, is the original ring-valued lift of pullback of regular functions. -/
theorem spacesStructureSheafMap_restriction_baseChange (f : X ⟶ Y) :
    ((smallEtaleToSpaces Y).sheafPushforwardContinuous RingCat.{u}
      (smallEtaleTopology Y) (spacesEtaleTopology Y)).map (spacesStructureSheafMap f) ≫
      (Functor.sheafPushforwardContinuousComp'
        (smallEtaleInclusion_comp_spacesEtalePullback f) RingCat.{u}
        (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)).hom.app
          (spacesStructureSheaf X) =
    (EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y) ≫
      EtaleRingedTopos.ringExtensionStructureMap f := by
  rw [← spacesStructureSheafMapSmall_spec]
  unfold spacesStructureSheafMapSmall
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The morphism of spaces-étale ringed sites associated to a morphism of algebraic spaces. -/
def spacesRingedHom (f : X ⟶ Y) :
    RingedSite.Hom (spacesRingedSite X) (spacesRingedSite Y) where
  base := spacesEtalePullback f
  isMorphismOfSites := spacesEtalePullback_isMorphismOfSites f
  structureSheafMap := spacesStructureSheafMap f

/-- The base functor of `spacesRingedHom f` is `spacesEtalePullback f`. -/
@[simp]
theorem spacesRingedHom_base (f : X ⟶ Y) :
    (spacesRingedHom f).base = spacesEtalePullback f :=
  rfl

/-- The structure-sheaf map of `spacesRingedHom f` is `spacesStructureSheafMap f`. -/
@[simp]
theorem spacesRingedHom_structureSheafMap (f : X ⟶ Y) :
    (spacesRingedHom f).structureSheafMap = spacesStructureSheafMap f :=
  rfl

/-- Coefficient-forgetful comparison for continuous pushforward along `spacesEtalePullback`. -/
def spacesRingedHom_forgetIso (f : X ⟶ Y) :
    (spacesEtalePullback f).sheafPushforwardContinuous RingCat.{u}
          (spacesEtaleTopology Y) (spacesEtaleTopology X) ⋙
        sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u}) ≅
      sheafCompose (spacesEtaleTopology X) (forget RingCat.{u}) ⋙
        (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
          (spacesEtaleTopology Y) (spacesEtaleTopology X) :=
  eqToIso
    (Functor.sheafPushforwardContinuous.compSheafCompose (spacesEtalePullback f)
      (forget RingCat.{u}) (spacesEtaleTopology Y) (spacesEtaleTopology X))

/-- The type-valued morphism of topoi presented by `spacesEtalePullback f` on sheaves of
types in universe `u`. -/
def spacesRingedMorphismOfTopoi (f : X ⟶ Y) :
    MorphismOfTopoiIn.{u + 1, u + 1, u + 1, u + 1, u}
      (spacesEtaleTopology Y) (spacesEtaleTopology X) where
  inverseImageFunctor :=
    LeftExactFunctor.of (spacesEtaleTypeInverseImage f)
  pushforward :=
    (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
      (spacesEtaleTopology Y) (spacesEtaleTopology X)
  adjunction :=
    spacesEtaleTypeAdjunction f

/-- The direct image of `spacesRingedMorphismOfTopoi f` is continuous sheaf pushforward
along `spacesEtalePullback f`. -/
theorem spacesRingedMorphismOfTopoi_pushforward (f : X ⟶ Y) :
    (spacesRingedMorphismOfTopoi f).pushforward =
      (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Y) (spacesEtaleTopology X) :=
  rfl

/-- Direct-image ring compatibility of `spacesRingedHom f`. -/
theorem spacesRingedHom_isRingCompatible (f : X ⟶ Y) :
    @Direct.IsRingCompatible (spacesRingedSite X) (spacesRingedSite Y) _ _
      (spacesRingedMorphismOfTopoi f)
      ((spacesEtalePullback f).sheafPushforwardContinuous RingCat.{u}
        (spacesEtaleTopology Y) (spacesEtaleTopology X))
      (spacesRingedHom_forgetIso f) (spacesStructureSheafMap f) :=
  sorry

/-- The morphism of spaces-étale ringed topoi associated to a morphism of algebraic spaces,
packaged by `ofDirectImage` so that `UnivLE.{u+1,u}` is not required. -/
def spacesRingedToposHom (f : X ⟶ Y) :
    RingedSite.ToposHom (spacesRingedSite X) (spacesRingedSite Y) :=
  @ofDirectImage (spacesRingedSite X) (spacesRingedSite Y) _ _
    (spacesRingedMorphismOfTopoi f)
    ((spacesEtalePullback f).sheafPushforwardContinuous RingCat.{u}
      (spacesEtaleTopology Y) (spacesEtaleTopology X))
    (spacesRingedHom_forgetIso f) (spacesStructureSheafMap f)
    (spacesRingedHom_isRingCompatible f)

/-- `spacesRingedToposHom f` is the `ofDirectImage` packaging of `spacesRingedHom f`. -/
theorem spacesRingedToposHom_eq (f : X ⟶ Y) :
    spacesRingedToposHom f =
      @ofDirectImage (spacesRingedSite X) (spacesRingedSite Y) _ _
        (spacesRingedMorphismOfTopoi f)
        ((spacesEtalePullback f).sheafPushforwardContinuous RingCat.{u}
          (spacesEtaleTopology Y) (spacesEtaleTopology X))
        (spacesRingedHom_forgetIso f) (spacesStructureSheafMap f)
        (spacesRingedHom_isRingCompatible f) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The spaces structure map is the mate of its specified direct presentation
for the actual transported Type-valued adjunction. -/
theorem spacesRingedToposHom_underlyingMap_mate (a : X ⟶ Y) :
    (spacesRingedToposHom a).underlyingMap =
      ((spacesRingedToposHom a).toTopos.adjunction.homEquiv _ _).symm
        ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
          (spacesStructureSheafMap a)) := by
  have h := EtaleRingedTopos.directPresentation_underlyingMap_mate
    (A := spacesRingedSite X) (B := spacesRingedSite Y)
    (spacesRingedMorphismOfTopoi a)
    ((spacesEtalePullback a).sheafPushforwardContinuous RingCat.{u}
      (spacesEtaleTopology Y) (spacesEtaleTopology X))
    (spacesRingedHom_forgetIso a) (spacesStructureSheafMap a)
    (spacesRingedHom_isRingCompatible a)
  change (spacesRingedToposHom a).underlyingMap =
    ((spacesRingedToposHom a).toTopos.adjunction.homEquiv _ _).symm
      ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
        (spacesStructureSheafMap a) ≫ 𝟙 _) at h
  simpa only [Category.comp_id] using h


/-- The projection and diagonal for the identity fibre product are inverse. -/
theorem spacesEtalePullbackIdIso_hom_inv_id (X : AlgebraicSpace S)
    (V : spacesEtaleSite X) :
    pullback.fst V.hom (𝟙 X) ≫
        pullback.lift (𝟙 V.left) V.hom (Category.comp_id V.hom).symm =
      𝟙 (pullback V.hom (𝟙 X)) :=
  by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact Category.comp_id _
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact (pullback.condition (f := V.hom) (g := 𝟙 X)).trans
        (Category.comp_id _)

/-- The identity base-change functor on the spaces-étale site is identified with the
identity functor by the projection from the chosen fibre product.  The inverse is the
diagonal map into that fibre product, so this comparison does not involve a choice of
an inverse object. -/
def spacesEtalePullbackIdIso (X : AlgebraicSpace S) :
    spacesEtalePullback (𝟙 X) ≅ 𝟭 (spacesEtaleSite X) :=
  NatIso.ofComponents
    (fun V ↦
      MorphismProperty.Over.isoMk
        { hom := pullback.fst V.hom (𝟙 X)
          inv := pullback.lift (𝟙 V.left) V.hom (Category.comp_id V.hom).symm
          hom_inv_id := spacesEtalePullbackIdIso_hom_inv_id X V
          inv_hom_id := by exact pullback.lift_fst _ _ _ }
        (by
          exact (pullback.condition (f := V.hom) (g := 𝟙 X)).trans
            (Category.comp_id _)))
    (by
      intro V W h
      apply MorphismProperty.Over.Hom.ext
      change pullback.lift _ _ _ ≫ pullback.fst W.hom (𝟙 X) =
        pullback.fst V.hom (𝟙 X) ≫ h.left
      exact pullback.lift_fst _ _ _)

/-- The continuous type-valued pushforward along an identity is the identity, using
`spacesEtalePullbackIdIso` and the canonical continuous-sheaf pushforward comparison. -/
def spacesEtaleTypePushforwardIdIso (X : AlgebraicSpace S) :
    (spacesEtalePullback (𝟙 X)).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology X) (spacesEtaleTopology X) ≅
      𝟭 (Sheaf (spacesEtaleTopology X) (Type u)) :=
  Functor.sheafPushforwardContinuousId' (spacesEtalePullbackIdIso X) (Type u)
    (spacesEtaleTopology X)

set_option backward.isDefEq.respectTransparency false in
/-- The direct-image structure map of the identity agrees with the projection
comparison of continuous ring-valued pushforwards. -/
theorem spacesStructureSheafMap_id (X : AlgebraicSpace S) :
    spacesStructureSheafMap (𝟙 X) ≫
        (Functor.sheafPushforwardContinuousId' (spacesEtalePullbackIdIso X)
          RingCat.{u} (spacesEtaleTopology X)).hom.app (spacesStructureSheaf X) =
      𝟙 _ := by
  let R := (smallEtaleToSpaces X).sheafPushforwardContinuous RingCat.{u}
    (smallEtaleTopology X) (spacesEtaleTopology X)
  let c := (EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app (structureSheaf X)
  let d := (Functor.sheafPushforwardContinuousId' (spacesEtalePullbackIdIso X)
    RingCat.{u} (spacesEtaleTopology X)).hom.app (spacesStructureSheaf X)
  have h : spacesStructureSheafMapSmall (𝟙 X) ≫ R.map d ≫ c = 𝟙 _ := by
    apply (EtaleRingedTopos.ringSmallEquivalence X).functor.map_injective
    ext U x
    let b := (SmallEtale.AtlasCharts.inclusion X).obj U.unop
    let a : (smallEtaleToSpaces X).obj b ⟶ (etaleBaseChange (𝟙 X)).obj b :=
      (spacesEtalePullbackIdIso X).inv.app ((smallEtaleToSpaces X).obj b) ≫
        (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).hom.app b
    let I := (SpacesEtale.AtlasCharts.inclusion X).op
    let P := ((EtaleRingedTopos.ringSmallEquivalence X).functor.obj
      (structureSheaf X)).obj
    have hc : c.hom.app (op b) = (I.ranCounit.app P).app U := by
      have hc := congrArg (fun α ↦ α.app U)
        (EtaleRingedTopos.ringExtensionRestrictionIso_hom_restrict X (structureSheaf X))
      change c.hom.app (op b) = _ at hc
      rw [hc]
      letI := EtaleRingedTopos.ringChartLimits X
      change (((SpacesEtale.AtlasCharts.inclusion X).sheafAdjunctionCocontinuous
        RingCat.{u} (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)).counit.app
          ((EtaleRingedTopos.ringSmallEquivalence X).functor.obj (structureSheaf X))).hom.app U = _
      rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom,
        Functor.ranAdjunction_counit]
    change (((EtaleRingedTopos.ringExtensionStructureMap (𝟙 X)).hom.app (op b) ≫
      (spacesStructureSheaf X).obj.map
        ((smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).hom.app b).op ≫
      (spacesStructureSheaf X).obj.map
        ((spacesEtalePullbackIdIso X).inv.app ((smallEtaleToSpaces X).obj b)).op ≫
      c.hom.app (op b)) x) = x
    erw [← Category.assoc
      ((spacesStructureSheaf X).obj.map
        ((smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).hom.app b).op)
      ((spacesStructureSheaf X).obj.map
        ((spacesEtalePullbackIdIso X).inv.app ((smallEtaleToSpaces X).obj b)).op)
      (c.hom.app (op b)), ← Functor.map_comp, ← op_comp]
    change (((EtaleRingedTopos.ringExtensionStructureMap (𝟙 X)).hom.app (op b) ≫
      (I.ran.obj P).map a.op ≫ c.hom.app (op b)) x) = x
    rw [hc]
    letI := EtaleRingedTopos.ringChartLimits X
    change ((limit.lift _ (EtaleRingedTopos.ringStructureCone (𝟙 X) b) ≫
      (I.ranObjObjIsoLimit P (op ((etaleBaseChange (𝟙 X)).obj b))).inv ≫
      (I.ran.obj P).map a.op ≫ (I.ranCounit.app P).app U) x) = x
    erw [Functor.ranObjObjIsoLimit_inv_π I P _ (StructuredArrow.mk (Y := U) a.op)]
    erw [limit.lift_π]
    have ha : a.left ≫ etaleBaseChangeSnd (𝟙 X) b = 𝟙 (ofOver b.left).functorOfPoints := by
      change (homFunctor (pullback.lift (𝟙 (ofOver b.left)) b.hom _) ≫
        pullback.lift (pullback.snd b.hom (𝟙 X))
          (pullback.fst b.hom (𝟙 X)) _) ≫
            pullback.snd (homFunctor (𝟙 X)) (homFunctor b.hom) = _
      rw [Category.assoc, pullback.lift_snd]
      change homFunctor (pullback.lift (𝟙 (ofOver b.left)) b.hom _ ≫
        pullback.fst b.hom (𝟙 X)) = _
      rw [pullback.lift_fst]
      rfl
    change (yonedaEquiv (a.left ≫ etaleBaseChangeSnd (𝟙 X) b)).left.appTop x = x
    erw [ha]
    rfl
  apply R.map_injective
  apply (cancel_mono c).1
  change R.map (spacesStructureSheafMap (𝟙 X) ≫ d) ≫ c = (𝟙 _) ≫ c
  rw [Functor.map_comp, ← spacesStructureSheafMapSmall_spec]
  change (c ≫ spacesStructureSheafMapSmall (𝟙 X)) ≫ R.map d ≫ c = 𝟙 _ ≫ c
  exact (Category.assoc c _ _).trans
    ((congrArg (fun m ↦ c ≫ m) h).trans
      ((Category.comp_id c).trans (Category.id_comp c).symm))

/-- The inverse-image functor of the spaces-étale morphism attached to an identity
morphism is the identity, by uniqueness of left adjoints to the explicit pushforward
comparison above. -/
def spacesEtaleTypeInverseImageIdIso (X : AlgebraicSpace S) :
    spacesEtaleTypeInverseImage (𝟙 X) ≅
      𝟭 (Sheaf (spacesEtaleTopology X) (Type u)) :=
  Adjunction.leftAdjointUniq
    (spacesEtaleTypeAdjunction (𝟙 X))
    (Adjunction.id.ofNatIsoRight (spacesEtaleTypePushforwardIdIso X).symm)

/-- The ring-valued inverse image of `spacesRingedToposHom (𝟙 X)` has the canonical
identity unitor induced from the type-valued one. -/
def spacesRingedToposHom_inverseImageIdIso (X : AlgebraicSpace S) :
    (spacesRingedToposHom (𝟙 X)).toTopos.ringInverseImage ≅
      𝟭 (Sheaf (spacesEtaleTopology X) RingCat.{u}) :=
  MorphismOfTopoiIn.ringInverseImageNatIso
      (f := (spacesRingedToposHom (𝟙 X)).toTopos)
      (g := MorphismOfTopoiIn.id (spacesEtaleTopology X))
      (spacesEtaleTypeInverseImageIdIso X) ≪≫
    MorphismOfTopoiIn.ringInverseImageIdIso.{u + 1, u + 1, u}
      (J₀ := spacesEtaleTopology X)

set_option maxHeartbeats 300000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image structure map is the mate of the constructed spaces map
after forgetting ring operations. -/
theorem spacesRingedToposHom_structureMap_underlying (f : X ⟶ Y) :
    (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        (spacesRingedToposHom f).structureMap =
      ((spacesEtaleTypeAdjunction f).homEquiv _ _).symm
        ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
          (spacesStructureSheafMap f)) := by
  ext U x
  change (((((spacesRingedMorphismOfTopoi f).internalRingAdjunction.homEquiv _ _).symm
    (Direct.internalMap (X := spacesRingedSite X) (Y := spacesRingedSite Y)
      (spacesRingedMorphismOfTopoi f)
      ((spacesEtalePullback f).sheafPushforwardContinuous RingCat.{u}
        (spacesEtaleTopology Y) (spacesEtaleTopology X))
      (spacesRingedHom_forgetIso f) (spacesStructureSheafMap f)
      (spacesRingedHom_isRingCompatible f))).hom).hom.app U) x = _
  simp only [MorphismOfTopoiIn.internalRingAdjunction,
    Functor.mapRingOfFiniteProductsAdjunction, Functor.mapRingAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  rfl

set_option maxHeartbeats 300000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identity's actual inverse-image structure map is the canonical unitor. -/
theorem spacesRingedToposHom_id_structureMap_eq (X : AlgebraicSpace S) :
    (spacesRingedToposHom (𝟙 X)).structureMap =
      (spacesRingedToposHom_inverseImageIdIso X).hom.app (spacesStructureSheaf X) := by
  let O := (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj
    (spacesStructureSheaf X)
  apply (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map_injective
  rw [spacesRingedToposHom_structureMap_underlying]
  have he : (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
      ((spacesRingedToposHom_inverseImageIdIso X).hom.app (spacesStructureSheaf X)) =
        (spacesEtaleTypeInverseImageIdIso X).hom.app O := by
    ext U x
    simp [spacesRingedToposHom_inverseImageIdIso,
      MorphismOfTopoiIn.ringInverseImageNatIso,
      MorphismOfTopoiIn.internalRingInverseImageNatIso,
      MorphismOfTopoiIn.ringInverseImageIdIso,
      MorphismOfTopoiIn.internalRingInverseImageIdIso,
      Functor.mapRingOfFiniteProductsNatIso, Functor.mapRingNatIso,
      Functor.mapRingOfFiniteProductsIdIso, Functor.mapRingIdIso]
    rfl
  rw [he]
  apply ((spacesEtaleTypeAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  change _ = ((spacesEtaleTypeAdjunction (𝟙 X)).homEquiv _ _)
    ((Adjunction.leftAdjointUniq (spacesEtaleTypeAdjunction (𝟙 X))
      (Adjunction.id.ofNatIsoRight (spacesEtaleTypePushforwardIdIso X).symm)).hom.app O)
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change _ = (spacesEtaleTypePushforwardIdIso X).inv.app O
  apply (cancel_mono ((spacesEtaleTypePushforwardIdIso X).hom.app O)).1
  rw [Iso.inv_hom_id_app]
  exact congrArg
    ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map)
    (spacesStructureSheafMap_id X)

/-- The identity spaces morphism has an invertible inverse-image structure map,
since its actual structure map is the canonical identity unitor. -/
theorem spacesRingedToposHom_id_structureMap_isIso (X : AlgebraicSpace S) :
    IsIso (spacesRingedToposHom (𝟙 X)).structureMap := by
  rw [spacesRingedToposHom_id_structureMap_eq]
  exact Iso.isIso_hom ((spacesRingedToposHom_inverseImageIdIso X).app
    (spacesStructureSheaf X))

end AlgebraicGeometry.AlgebraicSpace
