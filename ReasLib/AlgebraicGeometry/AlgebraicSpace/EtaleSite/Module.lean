module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BigStructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ModuleComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallToBig

/-! # Module functors on big and small étale sites of algebraic spaces -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Restriction of global sections along pullback projections is natural in the slice object. -/
theorem bigStructureSheafMap_naturality (f : Y ⟶ X)
    {U V : (Over X)ᵒᵖ} (h : U ⟶ V) :
    (Big.structureSheaf X).obj.map h ≫ Big.gammaMap (pullback.fst V.unop.hom f) =
      Big.gammaMap (pullback.fst U.unop.hom f) ≫
        (((Over.pullback f).sheafPushforwardContinuous RingCat.{u}
          (overEtaleTopology X) (overEtaleTopology Y)).obj
            (Big.structureSheaf Y)).obj.map h :=
  sorry

/-- The coefficient map on big étale sites induced by the pullback projections. -/
def bigStructureSheafMap (f : Y ⟶ X) :
    Big.structureSheaf X ⟶
      ((Over.pullback f).sheafPushforwardContinuous RingCat.{u}
        (overEtaleTopology X) (overEtaleTopology Y)).obj (Big.structureSheaf Y) :=
  InducedCategory.homMk
    { app := fun U => Big.gammaMap (pullback.fst U.unop.hom f)
      naturality := fun _ _ h => bigStructureSheafMap_naturality f h }

/-- The coefficient map at a slice object is restriction along its first pullback projection. -/
theorem bigStructureSheafMap_app (f : Y ⟶ X) (U : (Over X)ᵒᵖ) :
    (bigStructureSheafMap f).hom.app U =
      Big.gammaMap (pullback.fst U.unop.hom f) := rfl

/-- Identity maps on global sections are natural under postcomposition of slice objects. -/
theorem bigInverseStructureSheafMap_naturality (g : Y ⟶ X)
    {U V : (Over Y)ᵒᵖ} (h : U ⟶ V) :
    (Big.structureSheaf Y).obj.map h ≫ 𝟙 (Big.gamma V.unop.left) =
      𝟙 (Big.gamma U.unop.left) ≫
        (((Over.map g).sheafPushforwardContinuous RingCat.{u}
          (overEtaleTopology Y) (overEtaleTopology X)).obj
            (Big.structureSheaf X)).obj.map h :=
  sorry

/-- The coefficient map for postcomposition is the identity on global sections. -/
def bigInverseStructureSheafMap (g : Y ⟶ X) :
    Big.structureSheaf Y ⟶
      ((Over.map g).sheafPushforwardContinuous RingCat.{u}
        (overEtaleTopology Y) (overEtaleTopology X)).obj (Big.structureSheaf X) :=
  InducedCategory.homMk
    { app := fun U => 𝟙 (Big.gamma U.unop.left)
      naturality := fun _ _ h => bigInverseStructureSheafMap_naturality g h }

/-- Each component of the coefficient map for postcomposition is an identity. -/
theorem bigInverseStructureSheafMap_app (g : Y ⟶ X) (U : (Over Y)ᵒᵖ) :
    (bigInverseStructureSheafMap g).hom.app U = 𝟙 (Big.gamma U.unop.left) := rfl

end AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

namespace AlgebraicGeometry.AlgebraicSpace.Etale

/-- The geometric small étale module direct image is additive. -/
instance etaleSmallModulePushforward_additive {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint] :
    (etaleSmallModulePushforward f).Additive :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.Etale

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Module

open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Direct image of module sheaves on big étale slice sites. -/
def bigDirectImage (f : Y ⟶ X) :
    SheafOfModules.{u + 1} (Big.structureSheaf Y) ⥤
      SheafOfModules.{u + 1} (Big.structureSheaf X) :=
  SheafOfModules.pushforward.{u + 1} (bigStructureSheafMap f)

/-- Big étale module direct image is pushforward with the pullback-projection coefficient map. -/
theorem bigDirectImage_eq (f : Y ⟶ X) :
    bigDirectImage f = SheafOfModules.pushforward.{u + 1} (bigStructureSheafMap f) := rfl

/-- Restriction from the big site to spaces-étale objects with its actual coefficient map. -/
abbrev restrictToSpaces (Z : AlgebraicSpace S) :=
  SheafOfModules.pushforward.{u + 1}
    (SpacesToBig.relocalizationStructureSheafMap (𝟙 Z))

/-- The site square underlying the coefficient-compatible big/small comparison. -/
def directImageRestrictSiteIso (f : Y ⟶ X) :
    relocalizationFunctor (𝟙 X) ⋙ Over.pullback f ≅
      (smallEtaleToSpaces X ⋙ spacesEtalePullback f) ⋙
        SpacesToBig.relocalizationFunctor (𝟙 Y) := by
  have smallId : relocalizationFunctor (𝟙 X) = smallEtaleToBig X := by
    simp [relocalizationFunctor, smallEtaleToBig, Over.mapId_eq, Functor.comp_id]
  have spacesId : SpacesToBig.relocalizationFunctor (𝟙 Y) = spacesEtaleToBig Y := by
    simp [SpacesToBig.relocalizationFunctor, spacesEtaleToBig, Over.mapId_eq,
      Functor.comp_id]
  exact eqToIso (congrArg (fun F => F ⋙ Over.pullback f) smallId) ≪≫
    pullbackRelocalizationIso f ≪≫
    Functor.isoWhiskerRight (smallEtaleInclusion_comp_spacesEtalePullback f).symm
      (spacesEtaleToBig Y) ≪≫
    eqToIso (congrArg (fun F => (smallEtaleToSpaces X ⋙ spacesEtalePullback f) ⋙ F)
      spacesId.symm)

/-- Continuity of the small-chart/geometric-pullback composite. -/
instance directImageRestrictSmallSpaces_isContinuous (f : Y ⟶ X) :
    (smallEtaleToSpaces X ⋙ spacesEtalePullback f).IsContinuous
      (smallEtaleTopology X) (spacesEtaleTopology Y) :=
  Functor.isContinuous_comp _ _ _ (spacesEtaleTopology X) _

/-- Continuity of the spaces-étale presentation of the comparison square. -/
instance directImageRestrictSpacesBig_isContinuous (f : Y ⟶ X) :
    ((smallEtaleToSpaces X ⋙ spacesEtalePullback f) ⋙
      SpacesToBig.relocalizationFunctor (𝟙 Y)).IsContinuous
        (smallEtaleTopology X) (overEtaleTopology Y) :=
  Functor.isContinuous_comp _ _ _ (spacesEtaleTopology Y) _

/-- Continuity of big direct image followed by small-chart restriction. -/
instance directImageRestrictSmallBig_isContinuous (f : Y ⟶ X) :
    (relocalizationFunctor (𝟙 X) ⋙ Over.pullback f).IsContinuous
      (smallEtaleTopology X) (overEtaleTopology Y) :=
  Functor.isContinuous_comp _ _ _ (overEtaleTopology X) _

/-- The ringed-site square commutes with the specified coefficient maps. This is the
module, rather than merely additive, compatibility in Stacks 0DG9. -/
theorem directImageRestrict_coefficients (f : Y ⟶ X) :
    (smallToBigStructureSheafMap (𝟙 X) ≫
      ((relocalizationFunctor (𝟙 X)).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology X) (overEtaleTopology X)).map (bigStructureSheafMap f)) ≫
      (Functor.sheafPushforwardContinuousNatTrans (directImageRestrictSiteIso f).inv
        RingCat.{u} (smallEtaleTopology X) (overEtaleTopology Y)).app
          (Big.structureSheaf Y) =
    (smallChartStructureMap X ≫
      ((smallEtaleToSpaces X).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology X) (spacesEtaleTopology X)).map
          (spacesStructureSheafMap f)) ≫
      ((smallEtaleToSpaces X ⋙ spacesEtalePullback f).sheafPushforwardContinuous
        RingCat.{u} (smallEtaleTopology X) (spacesEtaleTopology Y)).map
          (SpacesToBig.relocalizationStructureSheafMap (𝟙 Y)) := by
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- The ringed-site square compares module direct image with spaces-étale restriction.
Both maps are induced by the site isomorphism and the coefficient equation. -/
def directImageRestrictSpacesIso (f : Y ⟶ X) :
    bigDirectImage f ⋙ relocalizationModuleFunctor (𝟙 X) ≅
      restrictToSpaces Y ⋙ (spacesRingedHom f).modulePushforward.{u + 1} ⋙
        smallChartModuleRestriction X :=
  SheafOfModules.pushforwardComp
      (F := relocalizationFunctor (𝟙 X)) (G := Over.pullback f)
      (J := smallEtaleTopology X) (K := overEtaleTopology X) (K' := overEtaleTopology Y)
      (smallToBigStructureSheafMap (𝟙 X)) (bigStructureSheafMap f) ≪≫
    SheafOfModules.pushforwardCongr₂
      (J := smallEtaleTopology X) (K := overEtaleTopology Y)
      (T := structureSheaf X) (S := Big.structureSheaf Y)
      (F := (smallEtaleToSpaces X ⋙ spacesEtalePullback f) ⋙
        SpacesToBig.relocalizationFunctor (𝟙 Y))
      (G := relocalizationFunctor (𝟙 X) ⋙ Over.pullback f)
      (smallToBigStructureSheafMap (𝟙 X) ≫
        ((relocalizationFunctor (𝟙 X)).sheafPushforwardContinuous RingCat.{u}
          (smallEtaleTopology X) (overEtaleTopology X)).map (bigStructureSheafMap f))
      (directImageRestrictSiteIso f).symm (directImageRestrict_coefficients f) ≪≫
    (SheafOfModules.pushforwardComp
      (F := smallEtaleToSpaces X ⋙ spacesEtalePullback f)
      (G := SpacesToBig.relocalizationFunctor (𝟙 Y))
      (J := smallEtaleTopology X) (K := spacesEtaleTopology Y) (K' := overEtaleTopology Y)
      (S := structureSheaf X) (R := spacesStructureSheaf Y) (R' := Big.structureSheaf Y)
      (smallChartStructureMap X ≫
        ((smallEtaleToSpaces X).sheafPushforwardContinuous RingCat.{u}
          (smallEtaleTopology X) (spacesEtaleTopology X)).map (spacesStructureSheafMap f))
      (SpacesToBig.relocalizationStructureSheafMap (𝟙 Y))).symm ≪≫
    Functor.isoWhiskerLeft (restrictToSpaces Y)
      (SheafOfModules.pushforwardComp
        (F := smallEtaleToSpaces X) (G := spacesEtalePullback f)
        (J := smallEtaleTopology X) (K := spacesEtaleTopology X) (K' := spacesEtaleTopology Y)
        (smallChartStructureMap X) (spacesStructureSheafMap f)).symm

/-- Restriction to small charts factors through the actual spaces-étale module restriction. -/
def restrictToSmallIso (Z : AlgebraicSpace S) :
    relocalizationModuleFunctor (𝟙 Z) ≅
      restrictToSpaces Z ⋙ smallChartModuleRestriction Z :=
  Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- The canonical module comparison of Stacks 0DG9. Its middle map is the explicit inverse
of the dense-chart presentation counit, constructed by gluing the adjunction unit. -/
def directImageRestrictUnderivedIso (f : Y ⟶ X)
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint] :
    bigDirectImage f ⋙ relocalizationModuleFunctor (𝟙 X) ≅
      relocalizationModuleFunctor (𝟙 Y) ⋙ etaleSmallModulePushforward f :=
  directImageRestrictSpacesIso f ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (restrictToSpaces Y) (smallChartModuleCounitIso Y).symm)
      ((spacesRingedHom f).modulePushforward.{u + 1} ⋙ smallChartModuleRestriction X) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictToSmallIso Y).symm
      (etaleSmallModulePushforward f)

/-- Big étale module direct image is additive. -/
instance bigDirectImage_additive (f : Y ⟶ X) :
    (bigDirectImage f).Additive where
  map_add := by
    intros
    ext U m
    rfl

/-- Inverse image on big étale module sheaves induced by postcomposition. -/
def bigInverseImage (g : Y ⟶ X) :
    SheafOfModules.{u + 1} (Big.structureSheaf X) ⥤
      SheafOfModules.{u + 1} (Big.structureSheaf Y) :=
  SheafOfModules.pushforward.{u + 1} (bigInverseStructureSheafMap g)

/-- Big étale module inverse image is pushforward with identity coefficient components. -/
theorem bigInverseImage_eq (g : Y ⟶ X) :
    bigInverseImage g =
      SheafOfModules.pushforward.{u + 1} (bigInverseStructureSheafMap g) := rfl

end AlgebraicGeometry.AlgebraicSpace.Etale.Module

end
