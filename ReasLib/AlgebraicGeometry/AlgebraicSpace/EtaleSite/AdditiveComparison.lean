module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveForget
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Hom
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.AffineSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRingInverseImage

/-!
# Additive comparisons on the étale sites of algebraic spaces

Explicit comparisons identify the additive sheaves underlying module direct images
and compare inverse images on the small and spaces étale sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace.Thickening
open Sheaf.InternalModule RingedSite.ToposHom
noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}}

/-- Forget ring-valued sheaves on the spaces-étale site to abelian groups. -/
abbrev forgetSpacesRing (X : AlgebraicSpace S) :
    Sheaf (spacesEtaleTopology X) RingCat.{u} ⥤
      Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u} :=
  sheafCompose (spacesEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})

/-- `forgetSpacesRing X` is sheaf composition with `forget₂ RingCat AddCommGrpCat`. -/
theorem forgetSpacesRing_eq (X : AlgebraicSpace S) :
    forgetSpacesRing X =
      sheafCompose (spacesEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u}) :=
  rfl

/-- The underlying type-valued sheaf of an `𝒪_X`-module agrees with forgetting the
additive sheaf `toSheaf`. -/
def toSheafUnderlyingIso (X : AlgebraicSpace S) (F : X.Modules) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((SheafOfModules.toSheaf (structureSheaf X)).obj F) ≅
      (ToInternal.underlying (structureSheaf X)).obj F where
  hom := { hom := { app := fun _ ↦ 𝟙 _, naturality := by intros; rfl } }
  inv := { hom := { app := fun _ ↦ 𝟙 _, naturality := by intros; rfl } }
  hom_inv_id := by ext U m; rfl
  inv_hom_id := by ext U m; rfl

/-- The forward map of `toSheafUnderlyingIso` is the identity on every section type. -/
theorem toSheafUnderlyingIso_hom_eq (X : AlgebraicSpace S) (F : X.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (toSheafUnderlyingIso X F).hom.hom.app U = 𝟙 _ :=
  rfl

/-- Named comparison from the underlying sheaf of `a_* F` to the geometric direct image
of the underlying sheaf of `F`. -/
def modulePushforwardForgetHom {X Y : AlgebraicSpace S} (a : X ⟶ Y) (F : X.Modules) :
    (ToInternal.underlying (structureSheaf Y)).obj ((Modules.pushforward a).obj F) ⟶
      (typePushforward a).obj ((ToInternal.underlying (structureSheaf X)).obj F) :=
  (ModulePushforward.forgetIso (ringedToposHom a)).hom.app F

/-- The underlying module direct-image comparison is the component of the canonical forgetful isomorphism. -/
theorem modulePushforwardForgetHom_eq {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : X.Modules) :
    modulePushforwardForgetHom a F =
      (ModulePushforward.forgetIso (ringedToposHom a)).hom.app F :=
  rfl

/-- Additivity of a specified map between underlying type-valued sheaves. -/
def typeHomIsAdditive {X : AlgebraicSpace S}
    {F G : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}}
    (f : (EtaleAdditive.ForgetComparison.forgetAdd X).obj F ⟶ (EtaleAdditive.ForgetComparison.forgetAdd X).obj G) : Prop :=
  ∀ U (x y : F.obj.obj U), ConcreteCategory.hom (f.hom.app U) (x + y) =
    @Add.add (G.obj.obj U) inferInstance
      (ConcreteCategory.hom (f.hom.app U) x) (ConcreteCategory.hom (f.hom.app U) y)

/-- The specified module direct-image comparison preserves addition sectionwise. -/
theorem modulePushforwardForgetAdd_add {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : X.Modules) :
    typeHomIsAdditive ((toSheafUnderlyingIso Y ((Modules.pushforward a).obj F)).hom ≫
      modulePushforwardForgetHom a F ≫
      (typePushforward a).map (toSheafUnderlyingIso X F).inv ≫
      (EtaleAdditive.directImageForgetIso a).inv.app
        ((SheafOfModules.toSheaf (structureSheaf X)).obj F)) := sorry

/-- Named additive comparison `toSheaf (a_* F) ⟶ a_* (toSheaf F)`, obtained from
`ModulePushforward.forgetIso` rather than a propositional sheaf equality. -/
def modulePushforwardForgetAdd {X Y : AlgebraicSpace S} (a : X ⟶ Y) (F : X.Modules) :
    (SheafOfModules.toSheaf (structureSheaf Y)).obj ((Modules.pushforward a).obj F) ⟶
      (EtaleAdditive.directImage a).obj ((SheafOfModules.toSheaf (structureSheaf X)).obj F) :=
  EtaleAdditive.ForgetComparison.homOfUnderlying (hadd := modulePushforwardForgetAdd_add a F)
    ((toSheafUnderlyingIso Y ((Modules.pushforward a).obj F)).hom ≫
      modulePushforwardForgetHom a F ≫
      (typePushforward a).map (toSheafUnderlyingIso X F).inv ≫
      (EtaleAdditive.directImageForgetIso a).inv.app
        ((SheafOfModules.toSheaf (structureSheaf X)).obj F))

/-- The additive direct-image comparison is the lift of its specified underlying sheaf map. -/
theorem modulePushforwardForgetAdd_eq {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : X.Modules) :
    modulePushforwardForgetAdd a F =
      EtaleAdditive.ForgetComparison.homOfUnderlying (hadd := modulePushforwardForgetAdd_add a F)
        ((toSheafUnderlyingIso Y ((Modules.pushforward a).obj F)).hom ≫
          modulePushforwardForgetHom a F ≫
          (typePushforward a).map (toSheafUnderlyingIso X F).inv ≫
          (EtaleAdditive.directImageForgetIso a).inv.app
            ((SheafOfModules.toSheaf (structureSheaf X)).obj F)) :=
  rfl

/-- The unit `𝒪`-module and the underlying additive structure sheaf agree. -/
def unitToForgetAddIso (X : AlgebraicSpace S) :
    (SheafOfModules.toSheaf (structureSheaf X)).obj
        (SheafOfModules.unit (structureSheaf X)) ≅
      (sheafCompose (smallEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf X) where
  hom := { hom := { app := fun _ ↦ 𝟙 _, naturality := by intros; rfl } }
  inv := { hom := { app := fun _ ↦ 𝟙 _, naturality := by intros; rfl } }
  hom_inv_id := by ext U m; rfl
  inv_hom_id := by ext U m; rfl

/-- The forward map of `unitToForgetAddIso` is the identity on every additive section group. -/
theorem unitToForgetAddIso_hom_eq (X : AlgebraicSpace S) (U : (smallEtaleSite X)ᵒᵖ) :
    (unitToForgetAddIso X).hom.hom.app U = 𝟙 _ :=
  rfl

/-- The specified module direct-image comparison preserves addition sectionwise. -/
theorem modulePushforwardForgetAddInv_add {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : X.Modules) :
    typeHomIsAdditive ((EtaleAdditive.directImageForgetIso a).hom.app
        ((SheafOfModules.toSheaf (structureSheaf X)).obj F) ≫
      (typePushforward a).map (toSheafUnderlyingIso X F).hom ≫
      (ModulePushforward.forgetIso (ringedToposHom a)).inv.app F ≫
      (toSheafUnderlyingIso Y ((Modules.pushforward a).obj F)).inv) := sorry

/-- Named additive comparison `i_* (toSheaf F) ⟶ toSheaf (i_* F)`, inverse to
`modulePushforwardForgetAdd`. -/
def modulePushforwardForgetAddInv {X Y : AlgebraicSpace S} (a : X ⟶ Y) (F : X.Modules) :
    (EtaleAdditive.directImage a).obj ((SheafOfModules.toSheaf (structureSheaf X)).obj F) ⟶
      (SheafOfModules.toSheaf (structureSheaf Y)).obj ((Modules.pushforward a).obj F) :=
  EtaleAdditive.ForgetComparison.homOfUnderlying (hadd := modulePushforwardForgetAddInv_add a F)
    ((EtaleAdditive.directImageForgetIso a).hom.app
        ((SheafOfModules.toSheaf (structureSheaf X)).obj F) ≫
      (typePushforward a).map (toSheafUnderlyingIso X F).hom ≫
      (ModulePushforward.forgetIso (ringedToposHom a)).inv.app F ≫
      (toSheafUnderlyingIso Y ((Modules.pushforward a).obj F)).inv)

/-- The reverse additive direct-image comparison lifts the inverse underlying sheaf comparison. -/
theorem modulePushforwardForgetAddInv_eq {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : X.Modules) :
    modulePushforwardForgetAddInv a F =
      EtaleAdditive.ForgetComparison.homOfUnderlying (hadd := modulePushforwardForgetAddInv_add a F)
        ((EtaleAdditive.directImageForgetIso a).hom.app
            ((SheafOfModules.toSheaf (structureSheaf X)).obj F) ≫
          (typePushforward a).map (toSheafUnderlyingIso X F).hom ≫
          (ModulePushforward.forgetIso (ringedToposHom a)).inv.app F ≫
          (toSheafUnderlyingIso Y ((Modules.pushforward a).obj F)).inv) :=
  rfl

/-- Type-valued restriction from spaces to the dense small étale subsite. -/
abbrev restrictSpacesType (X : AlgebraicSpace S) :
    Sheaf (spacesEtaleTopology X) (Type u) ⥤ Sheaf (smallEtaleTopology X) (Type u) :=
  (AlgebraicGeometry.AlgebraicSpace.smallEtaleToSpaces X).sheafPushforwardContinuous (Type u)
    (smallEtaleTopology X) (spacesEtaleTopology X)

/-- Direct-image comparison induced by the actual base-change square of site functors. -/
def smallSpacesPushforwardIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (morphismOfTopoi a).pushforward ≅
      (EtaleTopos.siteEquivalence X).inverse ⋙
        (spacesRingedToposHom a).toTopos.pushforward ⋙
          (EtaleTopos.siteEquivalence Y).functor :=
  Functor.isoWhiskerLeft (EtaleTopos.siteEquivalence X).inverse
    (Functor.sheafPushforwardContinuousComp'
      (smallEtaleInclusion_comp_spacesEtalePullback a) (Type u)
      (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)).symm

/-- The inverse-image mate of the specified direct-image comparison. -/
def smallSpacesInverseIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleTopos.siteEquivalence Y).inverse ⋙
        (spacesRingedToposHom a).toTopos.inverseImage ⋙
          (EtaleTopos.siteEquivalence X).functor ≅ (morphismOfTopoi a).inverseImage :=
  Adjunction.leftAdjointUniq
    ((((EtaleTopos.siteEquivalence Y).symm.toAdjunction.comp
      (spacesRingedToposHom a).toTopos.adjunction).comp
        (EtaleTopos.siteEquivalence X).toAdjunction).ofNatIsoRight
          (smallSpacesPushforwardIso a).symm)
    (morphismOfTopoi a).adjunction

/-- The small/spaces inverse comparison is the mate for the fixed transported
adjunction, rather than an arbitrary isomorphism of inverse-image functors. -/
theorem smallSpacesInverseIso_hom_adjunct {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology Y) (Type u)) :
    (((((EtaleTopos.siteEquivalence Y).symm.toAdjunction.comp
      (spacesRingedToposHom a).toTopos.adjunction).comp
        (EtaleTopos.siteEquivalence X).toAdjunction).ofNatIsoRight
          (smallSpacesPushforwardIso a).symm).homEquiv _ _)
      ((smallSpacesInverseIso a).hom.app F) =
        (morphismOfTopoi a).adjunction.unit.app F :=
  Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ F

set_option backward.isDefEq.respectTransparency false in
/-- On direct images, restriction of the actual spaces structure map agrees
with geometric pullback of regular functions through the fixed comparisons. -/
theorem spacesStructureMap_underlying_transport {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (restrictSpacesType Y).map
        ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
          (spacesStructureSheafMap a)) ≫
      (restrictSpacesType Y).map ((spacesRingedToposHom a).toTopos.pushforward.map
        ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X))) ≫
      (smallSpacesPushforwardIso a).inv.app (EtaleRingedTopos.structureTypes X) =
    (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
      ((EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y)) ≫
        EtaleRingedTopos.structureUnderlying a := by
  let c := Functor.sheafPushforwardContinuousComp'
    (smallEtaleInclusion_comp_spacesEtalePullback a) (Type u)
    (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)
  have hs := congrArg
    (fun h ↦ (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map h)
    (spacesStructureSheafMap_restriction_baseChange a)
  change (restrictSpacesType Y).map
      ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
        (spacesStructureSheafMap a)) ≫
      c.hom.app ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj
        (spacesStructureSheaf X)) =
    (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
      ((EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y)) ≫
    (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
      (EtaleRingedTopos.ringExtensionStructureMap a) at hs
  change _ ≫ _ ≫ c.hom.app _ = _
  erw [c.hom.naturality, ← Category.assoc, hs, Category.assoc]
  exact congrArg
    ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
      ((EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y)) ≫ ·)
    (EtaleRingedTopos.ringExtensionStructureMap_forget a)

/-- The small/spaces transport as a left-exact adjunction.  Its inverse image
is the specified extension, spaces inverse image, and restriction composite. -/
def smallSpacesTransportTopos {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u, u}
      (smallEtaleTopology Y) (smallEtaleTopology X) where
  inverseImageFunctor := LeftExactFunctor.of
    ((EtaleTopos.siteEquivalence Y).inverse ⋙
      (spacesRingedToposHom a).toTopos.inverseImage ⋙
        (EtaleTopos.siteEquivalence X).functor)
  pushforward := (EtaleTopos.siteEquivalence X).inverse ⋙
    (spacesRingedToposHom a).toTopos.pushforward ⋙
      (EtaleTopos.siteEquivalence Y).functor
  adjunction := ((EtaleTopos.siteEquivalence Y).symm.toAdjunction.comp
    (spacesRingedToposHom a).toTopos.adjunction).comp
      (EtaleTopos.siteEquivalence X).toAdjunction

/-- Lift the specified inverse-image mate to internal rings, then reconstruct
ring-valued sheaves.  No inverse is selected from an invertibility assertion. -/
def smallSpacesRingInverseIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (smallSpacesTransportTopos a).ringInverseImage ≅
      (morphismOfTopoi a).ringInverseImage :=
  MorphismOfTopoiIn.ringInverseImageNatIso
    (f := smallSpacesTransportTopos a) (g := morphismOfTopoi a)
    (smallSpacesInverseIso a)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The lifted ring mate has exactly the specified Type-valued mate as its
underlying arrow, with the canonical reconstruction comparisons exposed. -/
theorem smallSpacesRingInverseIso_forget {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology Y) RingCat.{u}) :
    (smallSpacesTransportTopos a).ringInverseImageForgetIso.hom.app R ≫
        (smallSpacesInverseIso a).hom.app
          ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj R) =
      (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
          ((smallSpacesRingInverseIso a).hom.app R) ≫
        (morphismOfTopoi a).ringInverseImageForgetIso.hom.app R := by
  change (smallSpacesTransportTopos a).inverseImage.map (𝟙 _) ≫
    (smallSpacesInverseIso a).hom.app _ =
      (smallSpacesInverseIso a).hom.app _ ≫ (morphismOfTopoi a).inverseImage.map (𝟙 _)
  exact (smallSpacesInverseIso a).hom.naturality (𝟙 _)

/-- Connect the actual spaces ring inverse image, restricted to the small
site, to the ring lift of the specified Type transport. -/
def smallSpacesRingTransportIso {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology Y) RingCat.{u}) :
    (EtaleRingedTopos.ringRestriction X).obj
        ((spacesRingedToposHom a).toTopos.ringInverseImage.obj
          ((EtaleRingedTopos.ringExtension Y).obj R)) ≅
      (smallSpacesTransportTopos a).ringInverseImage.obj R :=
  (EtaleRingedTopos.ringRestriction X).mapIso
      ((spacesRingedToposHom a).toTopos.ringInverseImage.mapIso
        (EtaleRingedTopos.ringExtensionLiftIso Y R)) ≪≫
    EtaleRingedTopos.ringRestrictionLiftIso X _ ≪≫
    (EtaleRingedTopos.ringRestrictionTopos X).ringInverseImage.mapIso
      (((MorphismOfTopoiIn.ringInverseImageCompIso
        (EtaleRingedTopos.ringExtensionTopos Y)
        (spacesRingedToposHom a).toTopos).app R).symm) ≪≫
    ((MorphismOfTopoiIn.ringInverseImageCompIso
      (MorphismOfTopoiIn.comp (EtaleRingedTopos.ringExtensionTopos Y)
        (spacesRingedToposHom a).toTopos)
      (EtaleRingedTopos.ringRestrictionTopos X)).app R).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The actual ring transport forgets to the two specified geometric factors.
In particular, the ring Kan extension comparison has not been replaced by an
arbitrary identification of its carrier. -/
theorem smallSpacesRingTransportIso_forget {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology Y) RingCat.{u}) :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        (smallSpacesRingTransportIso a R).hom ≫
      (smallSpacesTransportTopos a).ringInverseImageForgetIso.hom.app R =
    (restrictSpacesType X).map
        ((spacesRingedToposHom a).toTopos.ringInverseImageForgetIso.hom.app
          ((EtaleRingedTopos.ringExtension Y).obj R)) ≫
      (restrictSpacesType X).map ((spacesRingedToposHom a).toTopos.inverseImage.map
        ((EtaleAdditive.ringExtensionForgetIso Y).hom.app R)) := by
  have hE := EtaleRingedTopos.ringExtensionLiftIso_forget Y R
  have hid : (EtaleRingedTopos.ringExtensionTopos Y).ringInverseImageForgetIso.hom.app R =
      𝟙 _ := by
    change (EtaleTopos.extension Y).map (𝟙 _) = 𝟙 _
    exact (EtaleTopos.extension Y).map_id _
  have hE' : (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
      (EtaleRingedTopos.ringExtensionLiftIso Y R).hom =
        (EtaleAdditive.ringExtensionForgetIso Y).hom.app R :=
    (Category.comp_id _).symm.trans
      ((congrArg
        (fun k ↦ (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
          (EtaleRingedTopos.ringExtensionLiftIso Y R).hom ≫ k) hid).symm.trans hE)
  let RX := restrictSpacesType X
  let L := (spacesRingedToposHom a).toTopos.inverseImage
  let EY := EtaleTopos.extension Y
  let Q := (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj R
  let A := (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj
    ((EtaleRingedTopos.ringExtension Y).obj R)
  let e := (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
    (EtaleRingedTopos.ringExtensionLiftIso Y R).hom
  ext U r
  change ((RX.map (L.map (EY.map (𝟙 Q)))).hom.app U)
      (((RX.map (L.map (𝟙 (EY.obj Q)))).hom.app U)
        (((RX.map (L.map e)).hom.app U) r)) =
    ((RX.map (L.map ((EtaleAdditive.ringExtensionForgetIso Y).hom.app R))).hom.app U)
      (((RX.map (L.map (𝟙 A))).hom.app U) r)
  simp only [EY.map_id, L.map_id, RX.map_id]
  exact congrArg (fun k ↦ ((RX.map (L.map k)).hom.app U) r) hE'

/-- The specified small/spaces inverse-image mate on actual ring-valued
objects, obtained from the fixed extension and restriction comparisons. -/
def smallSpacesRingInverseComparison {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology Y) RingCat.{u}) :
    (EtaleRingedTopos.ringRestriction X).obj
        ((spacesRingedToposHom a).toTopos.ringInverseImage.obj
          ((EtaleRingedTopos.ringExtension Y).obj R)) ⟶
      (morphismOfTopoi a).ringInverseImage.obj R :=
  (smallSpacesRingTransportIso a R).hom ≫ (smallSpacesRingInverseIso a).hom.app R

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Forgetting this ring mate gives exactly the four factors of the original
closed-structure-sheaf comparison, for any ring sheaf on the small target site. -/
theorem smallSpacesRingInverseComparison_forget {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology Y) RingCat.{u}) :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        (smallSpacesRingInverseComparison a R) =
      (restrictSpacesType X).map
          ((spacesRingedToposHom a).toTopos.ringInverseImageForgetIso.hom.app
            ((EtaleRingedTopos.ringExtension Y).obj R)) ≫
        (restrictSpacesType X).map ((spacesRingedToposHom a).toTopos.inverseImage.map
          ((EtaleAdditive.ringExtensionForgetIso Y).hom.app R)) ≫
        (smallSpacesInverseIso a).hom.app
          ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj R) ≫
        (morphismOfTopoi a).ringInverseImageForgetIso.inv.app R := by
  let U := sheafCompose (smallEtaleTopology X) (forget RingCat.{u})
  let t := (restrictSpacesType X).map
      ((spacesRingedToposHom a).toTopos.ringInverseImageForgetIso.hom.app
        ((EtaleRingedTopos.ringExtension Y).obj R)) ≫
    (restrictSpacesType X).map ((spacesRingedToposHom a).toTopos.inverseImage.map
      ((EtaleAdditive.ringExtensionForgetIso Y).hom.app R))
  have hp : U.map (smallSpacesRingTransportIso a R).hom = t := by
    have h := smallSpacesRingTransportIso_forget a R
    have hi := EtaleRingedTopos.ringTransport_inverse_forget_hom
      (smallSpacesTransportTopos a) R
    exact (Category.comp_id _).symm.trans
      ((congrArg (fun k ↦ U.map (smallSpacesRingTransportIso a R).hom ≫ k) hi).symm.trans h)
  have hn : U.map ((smallSpacesRingInverseIso a).hom.app R) =
      (smallSpacesInverseIso a).hom.app
        ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj R) :=
    EtaleRingedTopos.ringTransport_natIso_hom_forget
      (smallSpacesTransportTopos a) (morphismOfTopoi a) (smallSpacesInverseIso a) R
  have hi := EtaleRingedTopos.ringTransport_inverse_forget_inv (morphismOfTopoi a) R
  calc
    U.map (smallSpacesRingInverseComparison a R) =
        U.map (smallSpacesRingTransportIso a R).hom ≫
          U.map ((smallSpacesRingInverseIso a).hom.app R) := U.map_comp _ _
    _ = t ≫ (smallSpacesInverseIso a).hom.app _ := congrArg₂ (fun p q ↦ p ≫ q) hp hn
    _ = (t ≫ (smallSpacesInverseIso a).hom.app _) ≫
        (morphismOfTopoi a).ringInverseImageForgetIso.inv.app R :=
      (Category.comp_id _).symm.trans (congrArg (fun k ↦
        (t ≫ (smallSpacesInverseIso a).hom.app _) ≫ k) hi.symm)
    _ = _ := by simp only [t, Category.assoc]

/-- Inverse mates for a transported adjunction are computed with the given
outer equivalences and their specified counit. -/
private theorem transportedAdjunction_symm
    {C : Type*} {D : Type*} {E : Type*} {F : Type*}
    [Category* C] [Category* D] [Category* E] [Category* F]
    (eY : C ≌ D) (eX : E ≌ F) {L : D ⥤ E} {R : E ⥤ D} (a : L ⊣ R)
    (P : C) (Q : F) (k : P ⟶ eY.inverse.obj (R.obj (eX.inverse.obj Q))) :
    (((eY.toAdjunction.comp a).comp eX.toAdjunction).homEquiv P Q).symm k =
      eX.functor.map ((a.homEquiv _ _).symm
        ((eY.toAdjunction.homEquiv _ _).symm k)) ≫ eX.counitIso.hom.app Q := by
  erw [Adjunction.comp_homEquiv]
  change (eX.toAdjunction.homEquiv _ _).symm
    (((eY.toAdjunction.comp a).homEquiv _ _).symm k) = _
  rw [Adjunction.homEquiv_counit]
  erw [Adjunction.comp_homEquiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified inverse-image comparison carries inverse mates to inverse
mates for the specified direct-image comparison. -/
theorem smallSpacesInverseIso_hom_mate {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (P : Sheaf (smallEtaleTopology Y) (Type u))
    (Q : Sheaf (smallEtaleTopology X) (Type u))
    (k : P ⟶ (morphismOfTopoi a).pushforward.obj Q) :
    (smallSpacesInverseIso a).hom.app P ≫
        ((morphismOfTopoi a).adjunction.homEquiv _ _).symm k =
      ((smallSpacesTransportTopos a).adjunction.homEquiv _ _).symm
        (k ≫ (smallSpacesPushforwardIso a).hom.app Q) := by
  let b := (smallSpacesTransportTopos a).adjunction.ofNatIsoRight
    (smallSpacesPushforwardIso a).symm
  have hu : (b.homEquiv _ _) ((smallSpacesInverseIso a).hom.app P) =
      (morphismOfTopoi a).adjunction.unit.app P :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app b (morphismOfTopoi a).adjunction P
  have he : (smallSpacesInverseIso a).hom.app P ≫
      ((morphismOfTopoi a).adjunction.homEquiv _ _).symm k =
        (b.homEquiv _ _).symm k := by
    apply (b.homEquiv _ _).injective
    rw [b.homEquiv_naturality_right, hu, Equiv.apply_symm_apply]
    exact ((morphismOfTopoi a).adjunction.homEquiv _ _).apply_symm_apply k
  exact he.trans (Adjunction.homEquiv_ofNatIsoRight_symm_apply
    (smallSpacesTransportTopos a).adjunction (smallSpacesPushforwardIso a).symm k)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The spaces ringed-topos structure map forgets to the inverse mate of its
actual continuous direct-image structure map. -/
theorem spacesStructureMap_forget {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        (spacesRingedToposHom a).structureMap =
      ((spacesRingedToposHom a).toTopos.adjunction.homEquiv
        ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj
          (spacesStructureSheaf Y))
        ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj
          (spacesStructureSheaf X))).symm
        ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
          (spacesStructureSheafMap a)) := by
  dsimp only [spacesRingedToposHom, RingedSite.ToposHom.ofDirectImage,
    RingedSite.ToposHom.Direct.inverseStructureMap,
    RingedSite.ToposHom.Direct.inverseMap]
  simp only [MorphismOfTopoiIn.internalRingAdjunction,
    Functor.mapRingOfFiniteProductsAdjunction, Functor.mapRingAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  ext U r
  change ((((spacesRingedMorphismOfTopoi a).adjunction.homEquiv
    ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj
      (spacesStructureSheaf Y))
    ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj
      (spacesStructureSheaf X))).symm
    ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
      (spacesStructureSheafMap a) ≫ 𝟙 _)).hom.app U) r = _
  erw [Category.comp_id]
  rfl

/-- Dense-site extension of the actual ring-valued direct-image map restricts
back to that map on small charts. -/
theorem spacesStructureSheafMap_restrict {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleRingedTopos.ringRestriction Y).map (spacesStructureSheafMap a) =
      (EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y) ≫
        spacesStructureSheafMapSmall a := by
  apply Sheaf.hom_ext
  exact Functor.IsCoverDense.sheafHom_restrict_eq _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The actual spaces direct-image structure map, transported by the fixed
ring-extension comparison, has the original small direct-image map as adjunct. -/
theorem spacesStructureSheafMap_type_adjunct {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    ((EtaleTopos.siteEquivalence Y).symm.toAdjunction.homEquiv _ _)
      ((EtaleAdditive.ringExtensionForgetIso Y).inv.app (structureSheaf Y) ≫
        (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
          (spacesStructureSheafMap a) ≫
        (spacesRingedToposHom a).toTopos.pushforward.map
          ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X))) =
      EtaleRingedTopos.structureUnderlying a ≫
        (smallSpacesPushforwardIso a).hom.app
          ((sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj
            (structureSheaf X)) := by
  let P := (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj (structureSheaf Y)
  let Q := (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj (structureSheaf X)
  have hs := congrArg
    (fun k ↦ (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map k)
    (spacesStructureSheafMap_restrict a)
  simp only [CategoryTheory.Functor.map_comp] at hs
  change (EtaleTopos.restriction Y).map
      ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
        (spacesStructureSheafMap a)) =
    (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        ((EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y)) ≫
      (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        (spacesStructureSheafMapSmall a) at hs
  have hy : (EtaleTopos.extensionRestrictionIso Y).inv.app P ≫
      (EtaleTopos.restriction Y).map
        ((EtaleAdditive.ringExtensionForgetIso Y).inv.app (structureSheaf Y)) ≫
      (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        ((EtaleRingedTopos.ringExtensionRestrictionIso Y).hom.app (structureSheaf Y)) =
      𝟙 _ := by
    erw [← EtaleRingedTopos.ringExtensionForgetIso_restriction Y (structureSheaf Y)]
    let e := (EtaleTopos.restriction Y).mapIso
      ((EtaleAdditive.ringExtensionForgetIso Y).app (structureSheaf Y))
    change (EtaleTopos.extensionRestrictionIso Y).inv.app P ≫
      e.inv ≫ e.hom ≫ (EtaleTopos.extensionRestrictionIso Y).hom.app P = 𝟙 _
    erw [← Category.assoc e.inv e.hom, e.inv_hom_id, Category.id_comp]
    exact (EtaleTopos.extensionRestrictionIso Y).inv_hom_id_app P
  rw [Adjunction.homEquiv_unit]
  change (EtaleTopos.extensionRestrictionIso Y).inv.app P ≫
    (EtaleTopos.restriction Y).map (_ ≫ _ ≫ _) = _
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hs]
  simp only [Category.assoc]
  have hcancel := congrArg
    (fun z ↦ z ≫
      (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        (spacesStructureSheafMapSmall a) ≫
      (EtaleTopos.restriction Y).map
        ((spacesRingedToposHom a).toTopos.pushforward.map
          ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X)))) hy
  simp only [Category.assoc, Category.id_comp] at hcancel
  rw [hcancel]
  let c := Functor.sheafPushforwardContinuousComp'
    (smallEtaleInclusion_comp_spacesEtalePullback a) (Type u)
    (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)
  change
    (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        (EtaleRingedTopos.ringExtensionStructureMap a) ≫
      c.inv.app ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj
        (spacesStructureSheaf X)) ≫ (EtaleTopos.restriction Y).map
        ((spacesRingedToposHom a).toTopos.pushforward.map
          ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X))) = _
  erw [← c.inv.naturality
    ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X))]
  rw [← Category.assoc]
  erw [EtaleRingedTopos.ringExtensionStructureMap_forget a]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The actual ring mate intertwines the two specified geometric structure maps. -/
theorem smallSpacesRingInverseComparison_structureMap {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    smallSpacesRingInverseComparison a (structureSheaf Y) ≫ (ringedToposHom a).structureMap =
      (EtaleRingedTopos.ringRestriction X).map (spacesRingedToposHom a).structureMap ≫
        (EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app (structureSheaf X) := by
  apply (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map_injective
  simp only [CategoryTheory.Functor.map_comp, smallSpacesRingInverseComparison_forget,
    EtaleRingedTopos.ringTransport_inverse_forget_hom,
    EtaleRingedTopos.ringTransport_inverse_forget_inv,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    EtaleRingedTopos.ringRestriction_map_forget]
  change
    (restrictSpacesType X).map ((spacesRingedToposHom a).toTopos.inverseImage.map
      ((EtaleAdditive.ringExtensionForgetIso Y).hom.app (structureSheaf Y))) ≫
      (smallSpacesInverseIso a).hom.app _ ≫
      (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        (EtaleRingedTopos.ringedHom a).structureMap = _
  erw [EtaleRingedTopos.ringedHom_structureMap_forget a,
    smallSpacesInverseIso_hom_mate a
      ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj (structureSheaf Y))
      ((sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj (structureSheaf X))
      (EtaleRingedTopos.structureUnderlying a)]
  erw [spacesStructureMap_forget a]
  erw [← EtaleRingedTopos.ringExtensionForgetIso_restriction X (structureSheaf X)]
  have ht := spacesStructureSheafMap_type_adjunct a
  have he := congrArg
    (fun k ↦ ((EtaleTopos.siteEquivalence Y).symm.toAdjunction.homEquiv _ _).symm k) ht
  rw [Equiv.symm_apply_apply] at he
  erw [transportedAdjunction_symm
    (EtaleTopos.siteEquivalence Y).symm (EtaleTopos.siteEquivalence X)
    (spacesRingedToposHom a).toTopos.adjunction
    ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj (structureSheaf Y))
    ((sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj (structureSheaf X))
    (EtaleRingedTopos.structureUnderlying a ≫
      (smallSpacesPushforwardIso a).hom.app
        ((sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj (structureSheaf X)))]
  erw [← he]
  erw [(spacesRingedToposHom a).toTopos.adjunction.homEquiv_naturality_left_symm,
    (spacesRingedToposHom a).toTopos.adjunction.homEquiv_naturality_right_symm]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  erw [← Category.assoc ((restrictSpacesType X).map
      ((spacesRingedToposHom a).toTopos.inverseImage.map
        ((EtaleAdditive.ringExtensionForgetIso Y).hom.app (structureSheaf Y)))),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] <;> rfl

/-- The small/spaces square, with its actual composite Type-valued adjunction. -/
def smallSpacesComparisonTopos {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u, u}
      (smallEtaleTopology Y) (smallEtaleTopology X) := by
  let E := (EtaleTopos.siteEquivalence Y).inverse
  let F := (spacesRingedToposHom a).toTopos.inverseImage
  let G := (EtaleTopos.siteEquivalence X).functor
  letI : PreservesFiniteLimits E := by dsimp [E]; infer_instance
  letI : PreservesFiniteLimits F :=
    LeftExactAdjunction.inverseImagePreservesFiniteLimits (spacesRingedToposHom a).toTopos
  letI : PreservesFiniteLimits G := by dsimp [G]; infer_instance
  letI := comp_preservesFiniteLimits E F
  letI := comp_preservesFiniteLimits (E ⋙ F) G
  exact {
    inverseImageFunctor := LeftExactFunctor.of ((E ⋙ F) ⋙ G)
    pushforward := (EtaleTopos.siteEquivalence X).inverse ⋙
      (spacesRingedToposHom a).toTopos.pushforward ⋙
        (EtaleTopos.siteEquivalence Y).functor
    adjunction := ((EtaleTopos.siteEquivalence Y).symm.toAdjunction.comp
      (spacesRingedToposHom a).toTopos.adjunction).comp
        (EtaleTopos.siteEquivalence X).toAdjunction }

/-- The internal-ring lift of the composite inverse image. -/
abbrev smallSpacesRingInverse {X Y : AlgebraicSpace S} (a : X ⟶ Y) :=
  (smallSpacesComparisonTopos a).ringInverseImage

/-- The internal-ring lift of the composite direct image. -/
abbrev smallSpacesRingPushforward {X Y : AlgebraicSpace S} (a : X ⟶ Y) :=
  (smallSpacesComparisonTopos a).ringDirectImage

/-- The lifted adjunction retains the actual Type adjunction. -/
abbrev smallSpacesRingAdjunction {X Y : AlgebraicSpace S} (a : X ⟶ Y) :=
  (smallSpacesComparisonTopos a).ringAdjunction

/-- Lift the specified direct-image comparison to ring-valued sheaves. -/
def smallSpacesPushforwardRingLiftIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (morphismOfTopoi a).ringDirectImage ≅ smallSpacesRingPushforward a :=
  MorphismOfTopoiIn.ringDirectImageNatIso
    (f := morphismOfTopoi a) (g := smallSpacesComparisonTopos a)
    (smallSpacesPushforwardIso a)

/-- The inverse-image mate of the ring-valued small/spaces direct-image comparison. -/
def smallSpacesInverseRingLiftIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    smallSpacesRingInverse a ≅ (morphismOfTopoi a).ringInverseImage := by
  let adj := (smallSpacesRingAdjunction a).ofNatIsoRight
    (smallSpacesPushforwardRingLiftIso a).symm
  exact Adjunction.leftAdjointUniq adj
    (morphismOfTopoi a).ringAdjunction

/-- The forward ring comparison is the lift of the specified Type-valued map. -/
theorem smallSpacesPushforwardRingLiftIso_hom {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (smallSpacesPushforwardRingLiftIso a).hom =
      MorphismOfTopoiIn.ringDirectImageNatTrans
        (f := morphismOfTopoi a) (g := smallSpacesComparisonTopos a)
        (smallSpacesPushforwardIso a).hom :=
  MorphismOfTopoiIn.ringDirectImageNatIso_hom
    (f := morphismOfTopoi a) (g := smallSpacesComparisonTopos a)
    (smallSpacesPushforwardIso a)

/-- The reverse ring comparison lifts the specified reverse Type-valued map. -/
theorem smallSpacesPushforwardRingLiftIso_inv {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (smallSpacesPushforwardRingLiftIso a).inv =
      MorphismOfTopoiIn.ringDirectImageNatTrans
        (f := smallSpacesComparisonTopos a) (g := morphismOfTopoi a)
        (smallSpacesPushforwardIso a).inv :=
  MorphismOfTopoiIn.ringDirectImageNatIso_inv
    (f := morphismOfTopoi a) (g := smallSpacesComparisonTopos a)
    (smallSpacesPushforwardIso a)

/-- Forgetting the lifted direct-image comparison recovers the specified Type map,
with both canonical direct-image forgetful comparisons displayed. -/
theorem smallSpacesPushforwardRingLiftIso_forget
    {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        ((smallSpacesPushforwardRingLiftIso a).hom.app R) ≫
      (smallSpacesComparisonTopos a).ringDirectImageForgetIso.hom.app R =
    (morphismOfTopoi a).ringDirectImageForgetIso.hom.app R ≫
      (smallSpacesPushforwardIso a).hom.app
        ((sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj R) := by
  rw [smallSpacesPushforwardRingLiftIso_hom]
  exact (MorphismOfTopoiIn.ringDirectImageNatTrans_forget
    (f := morphismOfTopoi a) (g := smallSpacesComparisonTopos a)
    (smallSpacesPushforwardIso a).hom R).symm

/-- Naturality of the ring-valued mate before endpoint transport. -/
theorem smallSpacesInverseRingLiftIso_hom_naturality
    {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    {R T : Sheaf (smallEtaleTopology Y) RingCat.{u}} (f : R ⟶ T) :
    (smallSpacesRingInverse a).map f ≫ (smallSpacesInverseRingLiftIso a).hom.app T =
      (smallSpacesInverseRingLiftIso a).hom.app R ≫
        (morphismOfTopoi a).ringInverseImage.map f :=
  (smallSpacesInverseRingLiftIso a).hom.naturality f

/-- The mate exchanges counits with the specified lifted direct-image comparison. -/
theorem smallSpacesInverseRingLiftIso_counit_exchange
    {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    (smallSpacesInverseRingLiftIso a).hom.app ((morphismOfTopoi a).ringDirectImage.obj R) ≫
        (morphismOfTopoi a).ringAdjunction.counit.app R =
      (smallSpacesRingInverse a).map ((smallSpacesPushforwardRingLiftIso a).hom.app R) ≫
        (smallSpacesRingAdjunction a).counit.app R :=
  Adjunction.leftAdjointUniq_hom_app_counit _ _ R

/-- The ring-valued mate preserves the unit on every small étale chart. -/
theorem smallSpacesInverseRingLiftIso_map_one {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology Y) RingCat.{u}) (U : (smallEtaleSite X)ᵒᵖ) :
    (((smallSpacesInverseRingLiftIso a).hom.app R).hom.app U).hom 1 = 1 :=
  map_one _

/-- The ring-valued mate preserves multiplication on every small étale chart. -/
theorem smallSpacesInverseRingLiftIso_map_mul {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology Y) RingCat.{u}) (U : (smallEtaleSite X)ᵒᵖ)
    (x y : ((smallSpacesRingInverse a).obj R).obj.obj U) :
    (((smallSpacesInverseRingLiftIso a).hom.app R).hom.app U).hom (x * y) =
      (((smallSpacesInverseRingLiftIso a).hom.app R).hom.app U).hom x *
        (((smallSpacesInverseRingLiftIso a).hom.app R).hom.app U).hom y :=
  map_mul _ x y

/-- Inverse image commutes with the underlying type of an additive sheaf:
the map is the adjunction mate of the additive unit and the direct-image comparison. -/
def inverseImageForgetAddHom {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    (morphismOfTopoi a).inverseImage.obj ((EtaleAdditive.ForgetComparison.forgetAdd Y).obj F) ⟶
      (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.inverseImage a).obj F) :=
  ((morphismOfTopoi a).adjunction.homEquiv _ _).symm
    ((EtaleAdditive.ForgetComparison.forgetAdd Y).map ((EtaleAdditive.adjunction a).unit.app F) ≫
      (EtaleAdditive.directImageForgetIso a).hom.app ((EtaleAdditive.inverseImage a).obj F))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed forgetful mate transports additive transposition to geometric
transposition. This uses the actual additive unit and naturality of direct-image
forgetting, rather than an assumed compatibility of structure maps. -/
theorem inverseImageForgetAddHom_comp {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
    (B : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (h : (EtaleAdditive.inverseImage a).obj A ⟶ B) :
    inverseImageForgetAddHom a A ≫
        (EtaleAdditive.ForgetComparison.forgetAdd X).map h =
      ((morphismOfTopoi a).adjunction.homEquiv _ _).symm
        ((EtaleAdditive.ForgetComparison.forgetAdd Y).map
            ((EtaleAdditive.adjunction a).homEquiv A B h) ≫
          (EtaleAdditive.directImageForgetIso a).hom.app B) := by
  unfold inverseImageForgetAddHom
  rw [← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  simp only [Category.assoc]
  have hn := congrArg
    ((EtaleAdditive.ForgetComparison.forgetAdd Y).map
      ((EtaleAdditive.adjunction a).unit.app A) ≫ ·)
    ((EtaleAdditive.directImageForgetIso a).hom.naturality h).symm
  exact hn.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (EtaleAdditive.directImageForgetIso a).hom.app B)
      ((EtaleAdditive.ForgetComparison.forgetAdd Y).map_comp
        ((EtaleAdditive.adjunction a).unit.app A)
        ((EtaleAdditive.directImage a).map h)).symm))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- In particular the actual additive counit composite has the expected
underlying geometric transpose for every specified direct-image map. -/
theorem inverseImageForgetAddHom_map_counit {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
    (B : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (δ : A ⟶ (EtaleAdditive.directImage a).obj B) :
    inverseImageForgetAddHom a A ≫
        (EtaleAdditive.ForgetComparison.forgetAdd X).map
          ((EtaleAdditive.inverseImage a).map δ ≫
            (EtaleAdditive.adjunction a).counit.app B) =
      ((morphismOfTopoi a).adjunction.homEquiv _ _).symm
        ((EtaleAdditive.ForgetComparison.forgetAdd Y).map δ ≫
          (EtaleAdditive.directImageForgetIso a).hom.app B) := by
  have hc : (((EtaleAdditive.adjunction a).homEquiv A B).symm δ) =
      (EtaleAdditive.inverseImage a).map δ ≫
        (EtaleAdditive.adjunction a).counit.app B :=
    @Adjunction.homEquiv_counit _ _ _ _ _ _ (EtaleAdditive.adjunction a) A B δ
  refine (congrArg (fun h ↦ inverseImageForgetAddHom a A ≫
    (EtaleAdditive.ForgetComparison.forgetAdd X).map h) hc).symm.trans ?_
  simpa only [Equiv.apply_symm_apply] using
    inverseImageForgetAddHom_comp a A B
      (((EtaleAdditive.adjunction a).homEquiv A B).symm δ)

/-- The canonical additive forgetful mate is invertible by its constructed inverse. -/
instance inverseImageForgetAddHom_isIso {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    IsIso (inverseImageForgetAddHom a F) := by
  exact (congrArg (fun f ↦ IsIso f)
    (EtaleAdditive.ForgetComparison.underlyingIso_hom_mate a F)).mp
      ((EtaleAdditive.ForgetComparison.underlyingIso a).app F).isIso_hom

/-- The inverse is the underlying reverse adjunction-comparison map. -/
def inverseImageForgetAddInv {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.inverseImage a).obj F) ⟶
      (morphismOfTopoi a).inverseImage.obj ((EtaleAdditive.ForgetComparison.forgetAdd Y).obj F) :=
  ((EtaleAdditive.ForgetComparison.underlyingIso a).app F).inv

/-- The original forward mate followed by its constructed inverse is the identity. -/
theorem inverseImageForgetAdd_hom_inv_id {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    inverseImageForgetAddHom a F ≫ inverseImageForgetAddInv a F = 𝟙 _ := by
  exact (congrArg (fun f ↦ f ≫ inverseImageForgetAddInv a F)
    (EtaleAdditive.ForgetComparison.underlyingIso_hom_mate a F)).symm.trans
      ((EtaleAdditive.ForgetComparison.underlyingIso a).app F).hom_inv_id

/-- The constructed inverse followed by the original forward mate is the identity. -/
theorem inverseImageForgetAdd_inv_hom_id {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    inverseImageForgetAddInv a F ≫ inverseImageForgetAddHom a F = 𝟙 _ := by
  exact (congrArg (fun f ↦ inverseImageForgetAddInv a F ≫ f)
    (EtaleAdditive.ForgetComparison.underlyingIso_hom_mate a F)).symm.trans
      ((EtaleAdditive.ForgetComparison.underlyingIso a).app F).inv_hom_id

/-- The underlying comparison for the inverse image of the structure sheaf,
composed from ring forgetting, dense-subsite Kan extension, and adjunction mates. -/
def restrictInverseImageTypeHom {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.restriction X).obj
      ((forgetSpacesRing X).obj ((spacesRingedToposHom a).toTopos.ringInverseImage.obj
        (spacesStructureSheaf Y)))) ⟶
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.inverseImage a).obj
      ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y))) :=
  (restrictSpacesType X).map
      ((spacesRingedToposHom a).toTopos.ringInverseImageForgetIso.hom.app
        (spacesStructureSheaf Y)) ≫
    (restrictSpacesType X).map ((spacesRingedToposHom a).toTopos.inverseImage.map
      ((EtaleAdditive.ringExtensionForgetIso Y).hom.app (structureSheaf Y))) ≫
    (smallSpacesInverseIso a).hom.app
      ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj (structureSheaf Y)) ≫
    inverseImageForgetAddHom a
      ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y))

/-- The first three factors of `restrictInverseImageTypeHom`, before the
comparison with additive inverse image. -/
def restrictInverseImageTypeK {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.restriction X).obj
      ((forgetSpacesRing X).obj ((spacesRingedToposHom a).toTopos.ringInverseImage.obj
        (spacesStructureSheaf Y)))) ⟶
      (morphismOfTopoi a).inverseImage.obj
        ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj
          (structureSheaf Y)) :=
  (restrictSpacesType X).map
      ((spacesRingedToposHom a).toTopos.ringInverseImageForgetIso.hom.app
        (spacesStructureSheaf Y)) ≫
    (restrictSpacesType X).map ((spacesRingedToposHom a).toTopos.inverseImage.map
      ((EtaleAdditive.ringExtensionForgetIso Y).hom.app (structureSheaf Y))) ≫
    (smallSpacesInverseIso a).hom.app
      ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj (structureSheaf Y))

/-- The original comparison factors through its specified geometric part. -/
theorem restrictInverseImageTypeHom_factor {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    restrictInverseImageTypeHom a = restrictInverseImageTypeK a ≫
      inverseImageForgetAddHom a
        ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
          (structureSheaf Y)) := by
  simp only [restrictInverseImageTypeHom, restrictInverseImageTypeK, Category.assoc]

/-- The three geometric factors in `restrictInverseImageTypeHom`, before the
final additive forgetful mate. -/
def restrictInverseImageTypeHomPrefix {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.restriction X).obj
      ((forgetSpacesRing X).obj ((spacesRingedToposHom a).toTopos.ringInverseImage.obj
        (spacesStructureSheaf Y)))) ⟶
    (morphismOfTopoi a).inverseImage.obj
      ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj (structureSheaf Y)) :=
  (restrictSpacesType X).map
      ((spacesRingedToposHom a).toTopos.ringInverseImageForgetIso.hom.app
        (spacesStructureSheaf Y)) ≫
    (restrictSpacesType X).map ((spacesRingedToposHom a).toTopos.inverseImage.map
      ((EtaleAdditive.ringExtensionForgetIso Y).hom.app (structureSheaf Y))) ≫
    (smallSpacesInverseIso a).hom.app
      ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj (structureSheaf Y))

@[simp] theorem restrictInverseImageTypeHom_eq_prefix_comp {X Y : AlgebraicSpace S}
    (a : X ⟶ Y) :
    restrictInverseImageTypeHom a =
      restrictInverseImageTypeHomPrefix a ≫
        inverseImageForgetAddHom a
          ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
            (structureSheaf Y)) := rfl

/-- The reverse structure-sheaf comparison composes the existing inverse factors in reverse order. -/
def restrictInverseImageTypeInv {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.inverseImage a).obj
      ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y))) ⟶
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.restriction X).obj
      ((forgetSpacesRing X).obj ((spacesRingedToposHom a).toTopos.ringInverseImage.obj
        (spacesStructureSheaf Y)))) :=
  inverseImageForgetAddInv a
      ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y)) ≫
    (smallSpacesInverseIso a).inv.app
      ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj (structureSheaf Y)) ≫
    (restrictSpacesType X).map ((spacesRingedToposHom a).toTopos.inverseImage.map
      ((EtaleAdditive.ringExtensionForgetIso Y).inv.app (structureSheaf Y))) ≫
    (restrictSpacesType X).map
      ((spacesRingedToposHom a).toTopos.ringInverseImageForgetIso.inv.app
        (spacesStructureSheaf Y))

/-- Package the four specified forgetful comparisons without selecting an inverse. -/
private def restrictInverseImageTypeFactorIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.restriction X).obj
      ((forgetSpacesRing X).obj ((spacesRingedToposHom a).toTopos.ringInverseImage.obj
        (spacesStructureSheaf Y)))) ≅
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj ((EtaleAdditive.inverseImage a).obj
      ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y))) :=
  (restrictSpacesType X).mapIso
      ((spacesRingedToposHom a).toTopos.ringInverseImageForgetIso.app
        (spacesStructureSheaf Y)) ≪≫
    (restrictSpacesType X).mapIso ((spacesRingedToposHom a).toTopos.inverseImage.mapIso
      ((EtaleAdditive.ringExtensionForgetIso Y).app (structureSheaf Y))) ≪≫
    (smallSpacesInverseIso a).app
      ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj (structureSheaf Y)) ≪≫
    (EtaleAdditive.ForgetComparison.underlyingIso a).app
      ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The specified reverse factors undo the original forward structure comparison. -/
theorem restrictInverseImageTypeHom_inv {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    restrictInverseImageTypeHom a ≫ restrictInverseImageTypeInv a = 𝟙 _ := by
  unfold restrictInverseImageTypeHom restrictInverseImageTypeInv inverseImageForgetAddInv
  have h : inverseImageForgetAddHom a
      ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y)) =
      (EtaleAdditive.ForgetComparison.underlyingIso a).hom.app
        ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
          (structureSheaf Y)) :=
    (EtaleAdditive.ForgetComparison.underlyingIso_hom_mate a _).symm
  rw [h]
  simpa only [restrictInverseImageTypeFactorIso, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Category.assoc] using
    (restrictInverseImageTypeFactorIso a).hom_inv_id

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The original forward factors undo the specified reverse structure comparison. -/
theorem restrictInverseImageTypeInv_hom {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    restrictInverseImageTypeInv a ≫ restrictInverseImageTypeHom a = 𝟙 _ := by
  unfold restrictInverseImageTypeHom restrictInverseImageTypeInv inverseImageForgetAddInv
  have h : inverseImageForgetAddHom a
      ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y)) =
      (EtaleAdditive.ForgetComparison.underlyingIso a).hom.app
        ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
          (structureSheaf Y)) :=
    (EtaleAdditive.ForgetComparison.underlyingIso_hom_mate a _).symm
  rw [h]
  simpa only [restrictInverseImageTypeFactorIso, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Category.assoc] using
    (restrictInverseImageTypeFactorIso a).inv_hom_id

/-- Each factor in the structure-sheaf inverse-image comparison is invertible. -/
instance restrictInverseImageTypeHom_isIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    IsIso (restrictInverseImageTypeHom a) :=
  ⟨⟨restrictInverseImageTypeInv a, restrictInverseImageTypeHom_inv a,
    restrictInverseImageTypeInv_hom a⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The small-versus-spaces comparison, with underlying maps fixed by adjunction mates. -/
def restrictInverseImageIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj
          ((spacesRingedToposHom a).toTopos.ringInverseImage.obj
            (spacesStructureSheaf Y))) ≅
      (EtaleAdditive.inverseImage a).obj
        ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
          (structureSheaf Y)) where
  hom := EtaleAdditive.ForgetComparison.homOfUnderlying (restrictInverseImageTypeHom a) (hadd := sorry)
  inv := EtaleAdditive.ForgetComparison.homOfUnderlying (restrictInverseImageTypeInv a) (hadd := sorry)
  hom_inv_id := by
    apply (EtaleAdditive.ForgetComparison.forgetAdd X).map_injective
    exact restrictInverseImageTypeHom_inv a
  inv_hom_id := by
    apply (EtaleAdditive.ForgetComparison.forgetAdd X).map_injective
    exact restrictInverseImageTypeInv_hom a


/-- Forgetting the original additive comparison recovers its specified Type map. -/
@[simp] theorem restrictInverseImageIso_hom_underlying {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).map (restrictInverseImageIso a).hom =
      restrictInverseImageTypeHom a := rfl

/-- Its reverse is the original reverse sequence of fixed factors. -/
@[simp] theorem restrictInverseImageIso_inv_underlying {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).map (restrictInverseImageIso a).inv =
      restrictInverseImageTypeInv a := rfl

/-- The additive structure sheaf on the small étale site. -/
abbrev smallStructureAdd (X : AlgebraicSpace S) :=
  (sheafCompose (smallEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).obj
    (structureSheaf X)

/-- Restriction of the extended structure sheaf recovers the small structure
sheaf. Both arrows come from the fixed dense-subsite comparison. -/
def restrictStructureAddIso (X : AlgebraicSpace S) :
    (EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
      (spacesStructureSheaf X)) ≅ smallStructureAdd X :=
  ((EtaleAdditive.continuousComposeIso (smallEtaleToSpaces X)
    (forget₂ RingCat AddCommGrpCat.{u}) (smallEtaleTopology X)
    (spacesEtaleTopology X)).symm.app (spacesStructureSheaf X)) ≪≫
  (sheafCompose (smallEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).mapIso
    ((EtaleRingedTopos.ringExtensionRestrictionIso X).app (structureSheaf X))

/-- Actual reduction of the inverse-image structure sheaf, as an additive
map on the small étale site. No inverse to reduction is used. -/
def smallClosedReduction {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    (EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
      (closedStructureSheaf i)) ⟶ smallStructureAdd X :=
  (EtaleAdditive.restriction X).map ((forgetSpacesRing X).map
    (closedStructureSheaf_structureMap i)) ≫ (restrictStructureAddIso X).hom

/-- The additive direct-image form of the small-site structure-sheaf map.

This is obtained from the actual module direct-image comparison at the unit module,
transporting its source and target along the explicit unit/forgetful isomorphisms.
Thus no inverse or choice of a lift is involved in this map. -/
def structureSheafMapAdd {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    smallStructureAdd X' ⟶ (EtaleAdditive.directImage i).obj (smallStructureAdd X) :=
  (unitToForgetAddIso X').inv ≫
    (SheafOfModules.toSheaf (structureSheaf X')).map
      (Modules.unitToPushforwardObjUnit i) ≫
    modulePushforwardForgetAdd i (SheafOfModules.unit (structureSheaf X)) ≫
    (EtaleAdditive.directImage i).map (unitToForgetAddIso X).hom

theorem structureSheafMapAdd_eq_unit_comparison {X X' : AlgebraicSpace S}
    (i : X ⟶ X') :
    structureSheafMapAdd i =
      (unitToForgetAddIso X').inv ≫
        (SheafOfModules.toSheaf (structureSheaf X')).map
          (Modules.unitToPushforwardObjUnit i) ≫
        modulePushforwardForgetAdd i (SheafOfModules.unit (structureSheaf X)) ≫
        (EtaleAdditive.directImage i).map (unitToForgetAddIso X).hom :=
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option backward.defeqAttrib.useBackward true in
/-- After the fixed direct-image comparison, the specified additive map is the
underlying small-site ringed-topos structure map. -/
theorem structureSheafMapAdd_underlying {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    (EtaleAdditive.ForgetComparison.forgetAdd X').map (structureSheafMapAdd i) ≫
        (EtaleAdditive.directImageForgetIso i).hom.app (smallStructureAdd X) =
      (ringedToposHom i).underlyingDirectImageMap := by
  simp only [structureSheafMapAdd, Functor.map_comp, Category.assoc]
  change (𝟙 _) ≫
      ((ringedToposHom i).underlyingDirectImageMap ≫
        (typePushforward i).map (𝟙 _) ≫
        (ModulePushforward.forgetIso (ringedToposHom i)).inv.app
          (SheafOfModules.unit (structureSheaf X))) ≫
      ((ModulePushforward.forgetIso (ringedToposHom i)).hom.app
          (SheafOfModules.unit (structureSheaf X)) ≫
        (typePushforward i).map (𝟙 _) ≫
        (EtaleAdditive.directImageForgetIso i).inv.app (smallStructureAdd X)) ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X').map
        ((EtaleAdditive.directImage i).map (𝟙 _)) ≫
      (EtaleAdditive.directImageForgetIso i).hom.app (smallStructureAdd X) = _
  have ht := (typePushforward i).map_id
    (RingedSite.Hom.underlyingStructureSheaf (ringedSite X))
  have ht' := (typePushforward i).map_id
    ((ToInternal.underlying (structureSheaf X)).obj
      (SheafOfModules.unit (structureSheaf X)))
  have ha := (EtaleAdditive.directImage i).map_id (smallStructureAdd X)
  have hf := (EtaleAdditive.ForgetComparison.forgetAdd X').map_id
    ((EtaleAdditive.directImage i).obj (smallStructureAdd X))
  simp only [ht, ht', ha, hf, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  all_goals
    change ((ringedToposHom i).underlyingDirectImageMap ≫
      (EtaleAdditive.directImageForgetIso i).inv.app (smallStructureAdd X)) ≫
      (EtaleAdditive.directImageForgetIso i).hom.app (smallStructureAdd X) = _
    exact (Category.assoc _ _ _).trans
      ((congrArg ((ringedToposHom i).underlyingDirectImageMap ≫ ·)
        ((EtaleAdditive.directImageForgetIso i).inv_hom_id_app (smallStructureAdd X))).trans
          (Category.comp_id _))

/-- Componentwise calculation of the additive direct-image structure map. -/
theorem structureSheafMapAdd_underlying_app {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (U : (smallEtaleSite X')ᵒᵖ) (x : (structureSheaf X').obj.obj U) :
    ((EtaleAdditive.directImageForgetIso i).hom.app (smallStructureAdd X)).hom.app U
        ((structureSheafMapAdd i).hom.app U x) =
      (ringedToposHom i).underlyingDirectImageMap.hom.app U x := by
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (congrArg (fun k ↦ k.hom.app U) (structureSheafMapAdd_underlying i)) x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual additive counit composite transports to the small-site
ringed-topos inverse-image structure map. -/
theorem structureSheafMapAdd_counit_underlying {X X' : AlgebraicSpace S}
    (i : X ⟶ X') :
    inverseImageForgetAddHom i (smallStructureAdd X') ≫
        (EtaleAdditive.ForgetComparison.forgetAdd X).map
          ((EtaleAdditive.inverseImage i).map (structureSheafMapAdd i) ≫
            (EtaleAdditive.adjunction i).counit.app (smallStructureAdd X)) =
      (ringedToposHom i).underlyingMap := by
  refine (inverseImageForgetAddHom_map_counit i _ _ _).trans ?_
  exact (congrArg (((morphismOfTopoi i).adjunction.homEquiv _ _).symm)
    ((structureSheafMapAdd_underlying i).trans
      (underlyingDirectImageMap_eq_adjunct (ringedToposHom i)))).trans
    (((morphismOfTopoi i).adjunction.homEquiv _ _).symm_apply_apply _)

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting actual reduction restricts the spaces structure map and then
uses the fixed ring extension counit. -/
theorem smallClosedReduction_underlying {X Y : AlgebraicSpace S} (i : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).map (smallClosedReduction i) =
      (restrictSpacesType X).map
        ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
          (closedStructureSheaf_structureMap i)) ≫
      (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
          (structureSheaf X)) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Actual reduction through the underlying spaces structure map. The final
comparison is computed by the ring extension restriction theorem. -/
theorem smallClosedReduction_underlying_spaces {X Y : AlgebraicSpace S} (i : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd X).map (smallClosedReduction i) =
      (restrictSpacesType X).map
        ((spacesRingedToposHom i).toTopos.ringInverseImageForgetIso.hom.app
          (spacesStructureSheaf Y)) ≫
      (restrictSpacesType X).map (spacesRingedToposHom i).underlyingMap ≫
      (restrictSpacesType X).map
        ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X)) ≫
      (EtaleTopos.extensionRestrictionIso X).hom.app
        ((sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj
          (structureSheaf X)) := by
  rw [smallClosedReduction_underlying,
    ← EtaleRingedTopos.ringExtensionForgetIso_restriction]
  simp only [RingedSite.ToposHom.underlyingMap, Functor.map_comp, Category.assoc]
  symm
  rw [← Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app, (restrictSpacesType X).map_id, Category.id_comp]
  rfl

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed geometric part of the inverse-image comparison transports the
small-site structure map to the restriction of the actual spaces structure map. -/
theorem restrictInverseImageTypeK_underlyingMap {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    restrictInverseImageTypeK a ≫ (ringedToposHom a).underlyingMap =
      (EtaleAdditive.ForgetComparison.forgetAdd X).map (smallClosedReduction a) := by
  let A := EtaleRingedTopos.structureTypes Y
  let B := EtaleRingedTopos.structureTypes X
  let EY := EtaleTopos.siteEquivalence Y
  let EX := EtaleTopos.siteEquivalence X
  let F := (spacesRingedToposHom a).toTopos
  let adjT := (((EY.symm.toAdjunction.comp F.adjunction).comp EX.toAdjunction).ofNatIsoRight
    (smallSpacesPushforwardIso a).symm)
  let dY := (EtaleAdditive.ringExtensionForgetIso Y).app (structureSheaf Y)
  let dX := (EtaleAdditive.ringExtensionForgetIso X).app (structureSheaf X)
  let QY := (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj
    (spacesStructureSheaf Y)
  let QX := (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj
    (spacesStructureSheaf X)
  let n : QY ⟶ F.pushforward.obj QX :=
    (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
      (spacesStructureSheafMap a)
  let m := (F.adjunction.homEquiv QY QX).symm n
  let t := F.inverseImage.map dY.inv ≫ m ≫ dX.hom
  have ht : (adjT.homEquiv A B)
      ((restrictSpacesType X).map t ≫ (EtaleTopos.extensionRestrictionIso X).hom.app B) =
      EtaleRingedTopos.structureUnderlying a := by
    dsimp only [adjT]
    erw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    erw [Equiv.trans_apply]
    erw [show (EX.toAdjunction.homEquiv _ _)
        ((restrictSpacesType X).map t ≫ (EtaleTopos.extensionRestrictionIso X).hom.app B) = t from
      (EX.toAdjunction.homEquiv _ _).apply_symm_apply t]
    erw [Adjunction.comp_homEquiv]
    erw [Equiv.trans_apply]
    dsimp only [t]
    erw [F.adjunction.homEquiv_naturality_left dY.inv (m ≫ dX.hom),
      F.adjunction.homEquiv_naturality_right m dX.hom,
      show (F.adjunction.homEquiv _ _) m = n from
        (F.adjunction.homEquiv _ _).apply_symm_apply n,
      Adjunction.homEquiv_unit]
    change (EtaleTopos.extensionRestrictionIso Y).inv.app A ≫
      (restrictSpacesType Y).map (dY.inv ≫ n ≫ F.pushforward.map dX.hom) ≫
      (smallSpacesPushforwardIso a).inv.app B = _
    simp only [Functor.map_comp, Category.assoc]
    erw [spacesStructureMap_underlying_transport a]
    erw [← EtaleRingedTopos.ringExtensionForgetIso_restriction Y (structureSheaf Y)]
    change (EtaleTopos.extensionRestrictionIso Y).inv.app A ≫
      (restrictSpacesType Y).map dY.inv ≫ (restrictSpacesType Y).map dY.hom ≫
      (EtaleTopos.extensionRestrictionIso Y).hom.app A ≫
      EtaleRingedTopos.structureUnderlying a = _
    erw [Iso.map_inv_hom_id_assoc dY (restrictSpacesType Y)]
    exact (EtaleTopos.extensionRestrictionIso Y).inv_hom_id_app_assoc A _
  have hu : (smallSpacesInverseIso a).hom.app A ≫
      ((morphismOfTopoi a).adjunction.homEquiv _ _).symm
        (EtaleRingedTopos.structureUnderlying a) =
      (restrictSpacesType X).map t ≫ (EtaleTopos.extensionRestrictionIso X).hom.app B := by
    apply (adjT.homEquiv A B).injective
    erw [ht]
    erw [Adjunction.homEquiv_naturality_right, smallSpacesInverseIso_hom_adjunct]
    simpa only [Adjunction.homEquiv_unit] using
      ((morphismOfTopoi a).adjunction.homEquiv _ _).apply_symm_apply
        (EtaleRingedTopos.structureUnderlying a)
  have hm : (spacesRingedToposHom a).underlyingMap = m :=
    spacesRingedToposHom_underlyingMap_mate a
  have hs : (ringedToposHom a).underlyingMap =
      ((morphismOfTopoi a).adjunction.homEquiv _ _).symm
        (EtaleRingedTopos.structureUnderlying a) := by
    dsimp only [RingedSite.ToposHom.underlyingMap]
    erw [EtaleRingedTopos.ringTransport_inverse_forget_inv (morphismOfTopoi a),
      Category.id_comp]
    exact EtaleRingedTopos.ringedHom_structureMap_forget a
  erw [hs]
  unfold restrictInverseImageTypeK
  erw [Category.assoc, Category.assoc, hu]
  erw [smallClosedReduction_underlying_spaces a, hm]
  dsimp only [t]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc]
  change (restrictSpacesType X).map
      (F.ringInverseImageForgetIso.hom.app (spacesStructureSheaf Y) ≫
        F.inverseImage.map dY.hom ≫ F.inverseImage.map dY.inv ≫ m ≫ dX.hom) ≫
      (EtaleTopos.extensionRestrictionIso X).hom.app B =
    (restrictSpacesType X).map
      (F.ringInverseImageForgetIso.hom.app (spacesStructureSheaf Y) ≫ m ≫ dX.hom) ≫
      (EtaleTopos.extensionRestrictionIso X).hom.app B
  erw [Iso.map_hom_inv_id_assoc dY F.inverseImage]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric three-factor prefix transports the spaces structure map to the actual small-site reduction. -/
theorem restrictInverseImageTypeHomPrefix_underlying {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    restrictInverseImageTypeHomPrefix a ≫ (ringedToposHom a).underlyingMap =
      (EtaleAdditive.ForgetComparison.forgetAdd X).map (smallClosedReduction a) := by
  let A := EtaleRingedTopos.structureTypes Y
  let B := EtaleRingedTopos.structureTypes X
  let EY := EtaleTopos.siteEquivalence Y
  let EX := EtaleTopos.siteEquivalence X
  let F := (spacesRingedToposHom a).toTopos
  let adjT := (((EY.symm.toAdjunction.comp F.adjunction).comp EX.toAdjunction).ofNatIsoRight
    (smallSpacesPushforwardIso a).symm)
  let dY := (EtaleAdditive.ringExtensionForgetIso Y).app (structureSheaf Y)
  let dX := (EtaleAdditive.ringExtensionForgetIso X).app (structureSheaf X)
  let QY := (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj
    (spacesStructureSheaf Y)
  let QX := (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj
    (spacesStructureSheaf X)
  let n : QY ⟶ F.pushforward.obj QX :=
    (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
      (spacesStructureSheafMap a)
  let m := (F.adjunction.homEquiv QY QX).symm n
  let t := F.inverseImage.map dY.inv ≫ m ≫ dX.hom
  have ht : (adjT.homEquiv A B)
      ((restrictSpacesType X).map t ≫ (EtaleTopos.extensionRestrictionIso X).hom.app B) =
      EtaleRingedTopos.structureUnderlying a := by
    dsimp only [adjT]
    erw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    erw [Equiv.trans_apply]
    erw [show (EX.toAdjunction.homEquiv _ _)
        ((restrictSpacesType X).map t ≫ (EtaleTopos.extensionRestrictionIso X).hom.app B) = t from
      (EX.toAdjunction.homEquiv _ _).apply_symm_apply t]
    erw [Adjunction.comp_homEquiv]
    erw [Equiv.trans_apply]
    dsimp only [t]
    erw [F.adjunction.homEquiv_naturality_left dY.inv (m ≫ dX.hom),
      F.adjunction.homEquiv_naturality_right m dX.hom,
      show (F.adjunction.homEquiv _ _) m = n from
        (F.adjunction.homEquiv _ _).apply_symm_apply n,
      Adjunction.homEquiv_unit]
    change (EtaleTopos.extensionRestrictionIso Y).inv.app A ≫
      (restrictSpacesType Y).map (dY.inv ≫ n ≫ F.pushforward.map dX.hom) ≫
      (smallSpacesPushforwardIso a).inv.app B = _
    simp only [Functor.map_comp, Category.assoc]
    erw [spacesStructureMap_underlying_transport a]
    erw [← EtaleRingedTopos.ringExtensionForgetIso_restriction Y (structureSheaf Y)]
    change (EtaleTopos.extensionRestrictionIso Y).inv.app A ≫
      (restrictSpacesType Y).map dY.inv ≫ (restrictSpacesType Y).map dY.hom ≫
      (EtaleTopos.extensionRestrictionIso Y).hom.app A ≫
      EtaleRingedTopos.structureUnderlying a = _
    erw [Iso.map_inv_hom_id_assoc dY (restrictSpacesType Y)]
    exact (EtaleTopos.extensionRestrictionIso Y).inv_hom_id_app_assoc A _
  have hu : (smallSpacesInverseIso a).hom.app A ≫
      ((morphismOfTopoi a).adjunction.homEquiv _ _).symm
        (EtaleRingedTopos.structureUnderlying a) =
      (restrictSpacesType X).map t ≫ (EtaleTopos.extensionRestrictionIso X).hom.app B := by
    apply (adjT.homEquiv A B).injective
    erw [ht]
    erw [Adjunction.homEquiv_naturality_right, smallSpacesInverseIso_hom_adjunct]
    simpa only [Adjunction.homEquiv_unit] using
      ((morphismOfTopoi a).adjunction.homEquiv _ _).apply_symm_apply
        (EtaleRingedTopos.structureUnderlying a)
  have hm : (spacesRingedToposHom a).underlyingMap = m :=
    spacesRingedToposHom_underlyingMap_mate a
  have hs : (ringedToposHom a).underlyingMap =
      ((morphismOfTopoi a).adjunction.homEquiv _ _).symm
        (EtaleRingedTopos.structureUnderlying a) := by
    dsimp only [RingedSite.ToposHom.underlyingMap]
    erw [EtaleRingedTopos.ringTransport_inverse_forget_inv (morphismOfTopoi a),
      Category.id_comp]
    exact EtaleRingedTopos.ringedHom_structureMap_forget a
  erw [hs]
  unfold restrictInverseImageTypeHomPrefix
  erw [Category.assoc, Category.assoc, hu]
  erw [smallClosedReduction_underlying_spaces a, hm]
  dsimp only [t]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc]
  change (restrictSpacesType X).map
      (F.ringInverseImageForgetIso.hom.app (spacesStructureSheaf Y) ≫
        F.inverseImage.map dY.hom ≫ F.inverseImage.map dY.inv ≫ m ≫ dX.hom) ≫
      (EtaleTopos.extensionRestrictionIso X).hom.app B =
    (restrictSpacesType X).map
      (F.ringInverseImageForgetIso.hom.app (spacesStructureSheaf Y) ≫ m ≫ dX.hom) ≫
      (EtaleTopos.extensionRestrictionIso X).hom.app B
  erw [Iso.map_hom_inv_id_assoc dY F.inverseImage]


set_option backward.isDefEq.respectTransparency false in
/-- The actual reduction is the counit composite of the additive structure map.

The proof is a sectionwise calculation through the fixed inverse-image comparison,
the unit of the additive adjunction, and the ringed-topos structure map. -/
theorem smallClosedReduction_eq_inverseImage_map_counit
    {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    (restrictInverseImageIso i).inv ≫ smallClosedReduction i =
      (EtaleAdditive.inverseImage i).map (structureSheafMapAdd i) ≫
        (EtaleAdditive.adjunction i).counit.app (smallStructureAdd X) := by
  apply (cancel_epi (restrictInverseImageIso i).hom).1
  rw [Iso.hom_inv_id_assoc]
  apply (EtaleAdditive.ForgetComparison.forgetAdd X).map_injective
  rw [Functor.map_comp, restrictInverseImageIso_hom_underlying,
    restrictInverseImageTypeHom_factor, Category.assoc,
    structureSheafMapAdd_counit_underlying, restrictInverseImageTypeK_underlyingMap]

/-- The additive structure map `f⁻¹ 𝒪_Y ⟶ 𝒪_X`, with the small/spaces
comparison fixed by its adjunction mates. -/
def inverseImageStructureAdd {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (EtaleAdditive.inverseImage f).obj (smallStructureAdd Y) ⟶ smallStructureAdd X :=
  (restrictInverseImageIso f).inv ≫ smallClosedReduction f

/-- The relative base reduction `q : (f ≫ t)⁻¹ 𝒪_{Y'} ⟶ f⁻¹ 𝒪_Y`.
It is the actual inverse image of `t^♯`, preceded by the composite inverse-image
comparison; in particular its target retains the relative base algebra. -/
def relativeBaseReduction {X Y Y' : AlgebraicSpace S} (f : X ⟶ Y) (t : Y ⟶ Y') :
    (EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
      (inverseImageBaseSheaf (f ≫ t))) ⟶
    (EtaleAdditive.inverseImage f).obj (smallStructureAdd Y) :=
  (EtaleAdditive.restriction X).map ((forgetSpacesRing X).map
    ((ringInverseImageCompAssocIso f t).hom.app (spacesStructureSheaf Y') ≫
      (spacesRingedToposHom f).toTopos.ringInverseImage.map
        (closedStructureSheaf_structureMap t))) ≫
    (restrictInverseImageIso f).hom

/-- The specified base algebra structure, viewed additively on the small site. -/
def closedAlgebraMapAdd {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (s : X ⟶ B) (s' : X' ⟶ B) (w : i ≫ s' = s) :
    (EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
      (inverseImageBaseSheaf s)) ⟶
    (EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
      (closedStructureSheaf i)) :=
  (EtaleAdditive.restriction X).map ((forgetSpacesRing X).map
    (closedAlgebraMap i s s' w))

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting and restricting the base algebra map commutes with reduction. -/
theorem closedAlgebraMapAdd_comp_smallClosedReduction {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (s : X ⟶ B) (s' : X' ⟶ B) (w : i ≫ s' = s) :
    closedAlgebraMapAdd i s s' w ≫ smallClosedReduction i =
      (EtaleAdditive.restriction X).map ((forgetSpacesRing X).map
        (closedAlgebraMap i s s' w ≫ closedStructureSheaf_structureMap i)) ≫
          (restrictStructureAddIso X).hom := by
  simp only [closedAlgebraMapAdd, smallClosedReduction, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse small/spaces factors cancel in the relative base reduction. -/
theorem relativeBaseReduction_comp_inverseImageStructureAdd {X Y Y' : AlgebraicSpace S}
    (f : X ⟶ Y) (t : Y ⟶ Y') :
    relativeBaseReduction f t ≫ inverseImageStructureAdd f =
      (EtaleAdditive.restriction X).map ((forgetSpacesRing X).map
        ((ringInverseImageCompAssocIso f t).hom.app (spacesStructureSheaf Y') ≫
          (spacesRingedToposHom f).toTopos.ringInverseImage.map
            (closedStructureSheaf_structureMap t) ≫
          (spacesRingedToposHom f).structureMap)) ≫
        (restrictStructureAddIso X).hom := by
  simp only [relativeBaseReduction, inverseImageStructureAdd, smallClosedReduction,
    Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual bottom and top reductions commute with the specified base
algebra map: `σ ≫ ρ = q ≫ β`. No compatibility is supplied by the caller. -/
theorem closedAlgebraMapAdd_reduction {X X' Y Y' : AlgebraicSpace S}
    (i : X ⟶ X') (f : X ⟶ Y) (t : Y ⟶ Y') (f' : X' ⟶ Y')
    (w : i ≫ f' = f ≫ t) :
    closedAlgebraMapAdd i (f ≫ t) f' w ≫ smallClosedReduction i =
      relativeBaseReduction f t ≫ inverseImageStructureAdd f := by
  rw [closedAlgebraMapAdd_comp_smallClosedReduction i (f ≫ t) f' w,
    relativeBaseReduction_comp_inverseImageStructureAdd f t,
    closedAlgebraMap_comp_structureMap i (f ≫ t) f' w]
  erw [closedStructureSheaf_structureMap_eq t,
    ringInverseImageCompAssocIso_structureMap f t]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
/-- The affine-chart reduction maps are surjective, hence the actual ring-sheaf map is locally surjective. -/
theorem thickeningStructureMap_locallySurjective {S : Scheme.{u}} {Y Y' : AlgebraicSpace S} (t : Y ⟶ Y') [IsThickening t] :
    Sheaf.IsLocallySurjective (closedStructureSheaf_structureMap t) := by
  let H := SpacesEtale.AtlasCharts.inclusion Y
  let J := SpacesEtale.AtlasCharts.topology Y
  haveI : Presheaf.IsLocallySurjective J
      (Functor.whiskerLeft H.op (closedStructureSheaf_structureMap t).hom) := by
    apply Presheaf.isLocallySurjective_of_surjective
    intro U
    let W := (equivSmallModel (AtlasInput.scheme Y).left.AffineEtale).inverse.obj U.unop
    haveI : IsAffine (H.obj U.unop).left := by
      change IsAffine (ofOver (PullbackFactory.SmallAtlas.schemeObject (AtlasInput.scheme Y)
        ((Scheme.AffineEtale.Spec (AtlasInput.scheme Y).left).obj W)))
      exact @AlgebraicSpace.instIsAffine_ofOver _ _
        (inferInstanceAs (AlgebraicGeometry.IsAffine (Scheme.Spec.obj W.left)))
    exact closedStructureSheaf_structureMap_app_surjective t (H.obj U.unop)
  exact Presheaf.isLocallySurjective_of_whisker J (spacesEtaleTopology Y) H
    (closedStructureSheaf_structureMap t).hom
    (Functor.IsDenseSubsite.coverPreserving J (spacesEtaleTopology Y) H)

set_option backward.isDefEq.respectTransparency false in
/-- The actual ring inverse image preserves local surjectivity, by its underlying type-valued inverse image. -/
theorem spacesRingInverseImage_map_locallySurjective {S : Scheme.{u}} {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    {A B : Sheaf (spacesEtaleTopology Y) RingCat.{u}} (g : A ⟶ B)
    [Sheaf.IsLocallySurjective g] :
    Sheaf.IsLocallySurjective ((spacesRingedToposHom a).toTopos.ringInverseImage.map g) := by
  let F := (spacesRingedToposHom a).toTopos
  let UX := sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})
  let UY := sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})
  haveI : Epi (UY.map g) := by infer_instance
  haveI : F.inverseImage.IsLeftAdjoint := F.adjunction.isLeftAdjoint
  haveI : Epi (F.inverseImage.map (UY.map g)) := by infer_instance
  have he : UX.map (F.ringInverseImage.map g) =
      F.ringInverseImageForgetIso.hom.app A ≫ F.inverseImage.map (UY.map g) ≫
        F.ringInverseImageForgetIso.inv.app B := by
    exact (NatIso.naturality_2 F.ringInverseImageForgetIso g).symm
  have h : Sheaf.IsLocallySurjective (UX.map (F.ringInverseImage.map g)) := by
    apply (Sheaf.isLocallySurjective_iff_epi _).2
    rw [he]
    haveI : IsIso (F.ringInverseImageForgetIso.hom.app A) :=
      (F.ringInverseImageForgetIso.app A).isIso_hom
    haveI : IsIso (F.ringInverseImageForgetIso.inv.app B) :=
      (F.ringInverseImageForgetIso.app B).isIso_inv
    exact epi_comp'
      (IsIso.epi_of_iso (F.ringInverseImageForgetIso.hom.app A))
      (epi_comp' (show Epi (F.inverseImage.map (UY.map g)) from inferInstance)
        (IsIso.epi_of_iso (F.ringInverseImageForgetIso.inv.app B)))
  exact (Presheaf.isLocallySurjective_iff_whisker_forget
    (spacesEtaleTopology X) (F.ringInverseImage.map g).hom).2 h

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting to addition and restricting to the small site preserves local surjectivity. -/
theorem restrictRingMap_locallySurjective {S : Scheme.{u}} (X : AlgebraicSpace S)
    {A B : Sheaf (spacesEtaleTopology X) RingCat.{u}} (g : A ⟶ B)
    [Sheaf.IsLocallySurjective g] :
    Sheaf.IsLocallySurjective
      ((EtaleAdditive.restriction X).map ((forgetSpacesRing X).map g)) := by
  haveI : Sheaf.IsLocallySurjective ((forgetSpacesRing X).map g) :=
    ⟨fun s ↦ Presheaf.imageSieve_mem (spacesEtaleTopology X) g.hom s⟩
  exact Presheaf.isLocallySurjective_whisker (smallEtaleTopology X) (spacesEtaleTopology X)
    (smallEtaleToSpaces X) ((forgetSpacesRing X).map g).hom

set_option backward.isDefEq.respectTransparency false in
/-- Inverse image of a thickening's reduction is an epimorphism of additive
sheaves; it need not be surjective on sections of an arbitrary chart. -/
theorem relativeBaseReduction_locallySurjective {X Y Y' : AlgebraicSpace S}
    (f : X ⟶ Y) (t : Y ⟶ Y') [IsThickening t] :
    Sheaf.IsLocallySurjective (relativeBaseReduction f t) := by
  haveI : Sheaf.IsLocallySurjective (closedStructureSheaf_structureMap t) :=
    thickeningStructureMap_locallySurjective t
  haveI : Sheaf.IsLocallySurjective
      ((spacesRingedToposHom f).toTopos.ringInverseImage.map
        (closedStructureSheaf_structureMap t)) :=
    spacesRingInverseImage_map_locallySurjective f (closedStructureSheaf_structureMap t)
  haveI : IsIso ((ringInverseImageCompAssocIso f t).hom.app (spacesStructureSheaf Y')) :=
    ((ringInverseImageCompAssocIso f t).app (spacesStructureSheaf Y')).isIso_hom
  haveI : Sheaf.IsLocallySurjective
      ((ringInverseImageCompAssocIso f t).hom.app (spacesStructureSheaf Y') ≫
        (spacesRingedToposHom f).toTopos.ringInverseImage.map
          (closedStructureSheaf_structureMap t)) := Sheaf.isLocallySurjective_comp _ _
  haveI : Sheaf.IsLocallySurjective ((EtaleAdditive.restriction X).map
      ((forgetSpacesRing X).map
        ((ringInverseImageCompAssocIso f t).hom.app (spacesStructureSheaf Y') ≫
          (spacesRingedToposHom f).toTopos.ringInverseImage.map
            (closedStructureSheaf_structureMap t)))) :=
    restrictRingMap_locallySurjective X _
  exact Sheaf.isLocallySurjective_comp _ _

/-- The underlying inverse-image map induced by a specified module map into
`𝒪_Y`. This compares only forgetful functors and geometric inverse images;
it does not extend scalars or select lifts of sections. -/
def moduleInverseImageToRestrictedRing {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (M : Y.Modules) (h : M ⟶ SheafOfModules.unit (structureSheaf Y)) :
    (ToInternal.underlying ((ringedToposHom f).toTopos.ringInverseImage.obj
      (structureSheaf Y))).obj
      (((ringedToposHom f).toTopos.moduleInverseImage (structureSheaf Y)).obj M) ⟶
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj
      ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
        (inverseImageBaseSheaf f))) :=
  ((ringedToposHom f).toTopos.moduleInverseImageForgetIso
    (structureSheaf Y)).hom.app M ≫
  (morphismOfTopoi f).inverseImage.map
    ((toSheafUnderlyingIso Y M).inv ≫
      (EtaleAdditive.ForgetComparison.forgetAdd Y).map
        ((SheafOfModules.toSheaf (structureSheaf Y)).map h ≫
          (unitToForgetAddIso Y).hom)) ≫
  inverseImageForgetAddHom f (smallStructureAdd Y) ≫ restrictInverseImageTypeInv f

set_option backward.isDefEq.respectTransparency false in
/-- The direct-image comparison is exactly the one used to define module
pullback composition, with the continuous-composition identity displayed. -/
theorem smallSpacesPushforwardIso_eq_typePushforwardFactor
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    smallSpacesPushforwardIso f = Modules.typePushforwardFactor f := by
  ext F U x
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The actual small/spaces direct-image comparisons respect the fixed
composition comparison. The middle factor is the specified dense-site
counit, rather than an identification supplied by the caller. -/
theorem smallSpacesPushforwardIso_comp {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Sheaf (smallEtaleTopology X) (Type u)) :
    (Modules.typePushforwardComp f g).hom.app F ≫
        (smallSpacesPushforwardIso (f ≫ g)).hom.app F =
      (typePushforward g).map ((smallSpacesPushforwardIso f).hom.app F) ≫
      (smallSpacesPushforwardIso g).hom.app
        ((EtaleTopos.restriction Y).obj
          (((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
            (spacesEtaleTopology Y) (spacesEtaleTopology X)).obj
            ((EtaleTopos.extension X).obj F))) ≫
      (EtaleTopos.restriction Z).map
        (((spacesEtalePullback g).sheafPushforwardContinuous (Type u)
          (spacesEtaleTopology Z) (spacesEtaleTopology Y)).map
          ((EtaleTopos.restrictionExtensionIso Y).inv.app
            (((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
            (spacesEtaleTopology Y) (spacesEtaleTopology X)).obj
              ((EtaleTopos.extension X).obj F)))) ≫
      (EtaleTopos.restriction Z).map
        ((spacesEtalePushforwardCompIso f g).hom.app
          ((EtaleTopos.extension X).obj F)) := by
  simp only [smallSpacesPushforwardIso_eq_typePushforwardFactor]
  simp only [Modules.typePushforwardComp, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.leftUnitor_hom_app, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.inv_hom_id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The adjointified unit of the actual site equivalence is the original
chart-extension unit.  The specified chart counit satisfies the triangle law
by `restrictionExtensionIso_inv_restriction`. -/
theorem smallSpacesSiteEquivalence_unitIso (X : AlgebraicSpace S) :
    (EtaleTopos.siteEquivalence X).unitIso = EtaleTopos.restrictionExtensionIso X := by
  apply Iso.ext_inv
  apply NatTrans.ext
  funext F
  apply (EtaleTopos.siteEquivalence X).functor.map_injective
  calc
    _ = (EtaleTopos.siteEquivalence X).counitIso.hom.app
        ((EtaleTopos.siteEquivalence X).functor.obj F) :=
      ((EtaleTopos.siteEquivalence X).counit_app_functor F).symm
    _ = _ := (EtaleTopos.restrictionExtensionIso_inv_restriction X F).symm

/-- Composition of the transported right adjoints.  The intermediate dense-site
factor is cancelled by the specified unit of the site equivalence. -/
def smallSpacesTransportPushforwardCompIso {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallSpacesTransportTopos f).pushforward ⋙
        (smallSpacesTransportTopos g).pushforward ≅
      (smallSpacesTransportTopos (f ≫ g)).pushforward :=
  let E := (EtaleTopos.siteEquivalence X).inverse
  let P := (spacesRingedToposHom f).toTopos.pushforward
  let R := (EtaleTopos.siteEquivalence Y).functor
  let D := (EtaleTopos.siteEquivalence Y).inverse
  let Q := (spacesRingedToposHom g).toTopos.pushforward
  let T := (EtaleTopos.siteEquivalence Z).functor
  Functor.associator E (P ⋙ R) (D ⋙ Q ⋙ T) ≪≫
    Functor.isoWhiskerLeft E (Functor.associator P R (D ⋙ Q ⋙ T)) ≪≫
    Functor.isoWhiskerLeft (E ⋙ P)
      (Functor.associator R D (Q ⋙ T) ≪≫
        Functor.isoWhiskerRight (EtaleTopos.siteEquivalence Y).unitIso.symm (Q ⋙ T) ≪≫
        Functor.leftUnitor (Q ⋙ T)) ≪≫
    Functor.isoWhiskerLeft E
      (Functor.associator P Q T ≪≫
        Functor.isoWhiskerRight (spacesEtalePushforwardCompIso f g) T)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Component formula for the specified transported direct-image composition.
This keeps subsequent mate proofs from unfolding the whole chain of functor isomorphisms. -/
theorem smallSpacesTransportPushforwardCompIso_hom_app {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (F : Sheaf (smallEtaleTopology X) (Type u)) :
    (smallSpacesTransportPushforwardCompIso f g).hom.app F =
      (EtaleTopos.siteEquivalence Z).functor.map
        ((spacesRingedToposHom g).toTopos.pushforward.map
          ((EtaleTopos.siteEquivalence Y).unitIso.inv.app
            ((spacesRingedToposHom f).toTopos.pushforward.obj
              ((EtaleTopos.siteEquivalence X).inverse.obj F)))) ≫
      (EtaleTopos.siteEquivalence Z).functor.map
        ((spacesEtalePushforwardCompIso f g).hom.app
          ((EtaleTopos.siteEquivalence X).inverse.obj F)) := by
  simp only [smallSpacesTransportPushforwardCompIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.leftUnitor_hom_app, Iso.symm_hom, Category.id_comp, Category.comp_id,
    Category.assoc, Functor.comp_map, Functor.comp_obj]
  all_goals
    repeat first
    | erw [Category.id_comp]
    | erw [Category.comp_id]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Functor-level form of the right-adjoint composition law. -/
theorem smallSpacesPushforwardIso_comp_iso {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    Modules.typePushforwardComp f g ≪≫ smallSpacesPushforwardIso (f ≫ g) =
      Functor.isoWhiskerLeft (typePushforward f) (smallSpacesPushforwardIso g) ≪≫
      Functor.isoWhiskerRight (smallSpacesPushforwardIso f)
        (smallSpacesTransportTopos g).pushforward ≪≫
      smallSpacesTransportPushforwardCompIso f g := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  let N := (spacesRingedToposHom f).toTopos.pushforward.obj
    ((EtaleTopos.siteEquivalence X).inverse.obj F)
  let d := (spacesEtalePushforwardCompIso f g).hom.app
    ((EtaleTopos.siteEquivalence X).inverse.obj F)
  let T := (EtaleTopos.siteEquivalence Z).functor.map
      ((spacesRingedToposHom g).toTopos.pushforward.map
        ((EtaleTopos.restrictionExtensionIso Y).inv.app N)) ≫
    (EtaleTopos.siteEquivalence Z).functor.map d
  have hu := congrArg
    (fun e : 𝟭 (Sheaf (spacesEtaleTopology Y) (Type u)) ≅
        (EtaleTopos.siteEquivalence Y).functor ⋙ (EtaleTopos.siteEquivalence Y).inverse ↦
      (EtaleTopos.siteEquivalence Z).functor.map
          ((spacesRingedToposHom g).toTopos.pushforward.map (e.inv.app N)) ≫
        (EtaleTopos.siteEquivalence Z).functor.map d)
    (smallSpacesSiteEquivalence_unitIso Y)
  have ht : (smallSpacesTransportPushforwardCompIso f g).hom.app F = T :=
    (smallSpacesTransportPushforwardCompIso_hom_app f g F).trans hu
  have h := smallSpacesPushforwardIso_comp f g F
  have hn := (smallSpacesPushforwardIso g).hom.naturality_assoc
    ((smallSpacesPushforwardIso f).hom.app F) T
  change (Modules.typePushforwardComp f g).hom.app F ≫
      (smallSpacesPushforwardIso (f ≫ g)).hom.app F =
    (smallSpacesPushforwardIso g).hom.app ((typePushforward f).obj F) ≫
      (smallSpacesTransportTopos g).pushforward.map ((smallSpacesPushforwardIso f).hom.app F) ≫
      (smallSpacesTransportPushforwardCompIso f g).hom.app F
  exact h.trans (hn.trans (congrArg
    (fun k ↦ (smallSpacesPushforwardIso g).hom.app ((typePushforward f).obj F) ≫
      (smallSpacesTransportTopos g).pushforward.map ((smallSpacesPushforwardIso f).hom.app F) ≫ k)
    ht.symm))

set_option backward.isDefEq.respectTransparency false in
/-- The fixed comparison is the conjugate of the specified right-adjoint
comparison.  This follows from its actual transported adjunction. -/
theorem smallSpacesInverseIso_conjugate {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    conjugateEquiv (morphismOfTopoi f).adjunction
      (smallSpacesTransportTopos f).adjunction (smallSpacesInverseIso f).hom =
        (smallSpacesPushforwardIso f).hom := by
  apply NatTrans.ext
  funext Q
  apply (((smallSpacesTransportTopos f).adjunction.homEquiv _ _).symm).injective
  erw [Adjunction.homEquiv_counit, conjugateEquiv_counit]
  have h := smallSpacesInverseIso_hom_mate f
    (P := (morphismOfTopoi f).pushforward.obj Q) (Q := Q) (𝟙 _)
  simp only [Adjunction.homEquiv_counit] at h ⊢
  erw [CategoryTheory.Functor.map_id] at h
  simpa only [Category.id_comp] using h

/-- Reverse conjugation uses the inverse of the same specified comparison. -/
theorem smallSpacesInverseIso_inv_conjugate {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    conjugateEquiv (smallSpacesTransportTopos f).adjunction
      (morphismOfTopoi f).adjunction (smallSpacesInverseIso f).inv =
        (smallSpacesPushforwardIso f).inv := by
  have h : conjugateIsoEquiv (morphismOfTopoi f).adjunction
      (smallSpacesTransportTopos f).adjunction (smallSpacesInverseIso f) =
      smallSpacesPushforwardIso f := Iso.ext (smallSpacesInverseIso_conjugate f)
  exact congrArg Iso.inv h

/-- The composition comparison for the transported inverse images, obtained as
the mate of the actual continuous direct-image composition and dense-site
cancellation, with no choice of an isomorphism. -/
def smallSpacesTransportInverseCompIso {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallSpacesTransportTopos g).inverseImage ⋙
        (smallSpacesTransportTopos f).inverseImage ≅
      (smallSpacesTransportTopos (f ≫ g)).inverseImage :=
  Adjunction.leftAdjointCompIso (smallSpacesTransportTopos g).adjunction
    (smallSpacesTransportTopos f).adjunction
    (smallSpacesTransportTopos (f ≫ g)).adjunction
    (smallSpacesTransportPushforwardCompIso f g)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The inverse comparisons respect composition: this is the mate of
`smallSpacesPushforwardIso_comp_iso`, for the specified adjunctions. -/
theorem smallSpacesInverseIso_comp_mate {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.isoWhiskerLeft (smallSpacesTransportTopos g).inverseImage
        (smallSpacesInverseIso f) ≪≫
      Functor.isoWhiskerRight (smallSpacesInverseIso g) (morphismOfTopoi f).inverseImage ≪≫
      SquareZeroExtension.inverseImageCompIso f g =
    smallSpacesTransportInverseCompIso f g ≪≫ smallSpacesInverseIso (f ≫ g) := by
  apply Iso.ext_inv
  apply (conjugateEquiv
    ((smallSpacesTransportTopos g).adjunction.comp
      (smallSpacesTransportTopos f).adjunction)
    (morphismOfTopoi (f ≫ g)).adjunction).injective
  simp only [Iso.trans_inv, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Category.assoc]
  rw [← conjugateEquiv_comp _
    ((morphismOfTopoi g).adjunction.comp (morphismOfTopoi f).adjunction),
    ← conjugateEquiv_comp _
      ((smallSpacesTransportTopos g).adjunction.comp (morphismOfTopoi f).adjunction),
    ← conjugateEquiv_comp _ (smallSpacesTransportTopos (f ≫ g)).adjunction]
  simp only [conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
    smallSpacesInverseIso_inv_conjugate, SquareZeroExtension.inverseImageCompIso,
    smallSpacesTransportInverseCompIso, Adjunction.conjugateEquiv_leftAdjointCompIso_inv]
  have h := congrArg Iso.inv (smallSpacesPushforwardIso_comp_iso f g)
  simp only [Iso.trans_inv, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv] at h
  apply (cancel_epi (smallSpacesTransportPushforwardCompIso f g).inv).1
  apply (cancel_mono (Modules.typePushforwardComp f g).inv).1
  dsimp only [morphismOfTopoi, EtaleRingedTopos.topos, typePushforward,
    smallSpacesTransportTopos] at h ⊢
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem cancelEquivalenceHomEquiv
    {C D : Type*} [Category* C] [Category* D] (e : C ≌ D)
    {P Q : C} (b : e.inverse.obj (e.functor.obj P) ⟶ Q) :
    (e.toAdjunction.homEquiv _ _)
        ((e.symm.toAdjunction.homEquiv _ _) b) ≫ e.unitIso.inv.app Q =
      e.unitIso.hom.app P ≫ b := by
  change (e.unitIso.hom.app P ≫ e.inverse.map
    (e.counitIso.inv.app (e.functor.obj P) ≫ e.functor.map b)) ≫
      e.unitIso.inv.app Q = _
  erw [e.inverse.map_comp, ← Equivalence.unit_app_inverse]
  erw [Category.assoc, Category.assoc, Equivalence.unitInv_naturality,
    Iso.hom_inv_id_app_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem comparisonUniqHomEquiv
    {C D : Type*} [Category* C] [Category* D]
    {L L' : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R)
    {P : C} {Q : D} (m : L'.obj P ⟶ Q) :
    a.homEquiv _ _ ((Adjunction.leftAdjointUniq a b).hom.app P ≫ m) =
      b.homEquiv _ _ m := by
  change a.unit.app P ≫ R.map ((Adjunction.leftAdjointUniq a b).hom.app P ≫ m) =
    b.unit.app P ≫ R.map m
  erw [R.map_comp, ← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app]

set_option backward.isDefEq.respectTransparency false in
private theorem transportedCompExpansionHomEquiv
    {C C' D D' E E' : Type*}
    [Category* C] [Category* C'] [Category* D] [Category* D']
    [Category* E] [Category* E']
    (eZ : C ≌ C') (eY : D ≌ D') (eX : E ≌ E')
    {Lg : C ⥤ D} {Rg : D ⥤ C} (ag : Lg ⊣ Rg)
    {Lf : D ⥤ E} {Rf : E ⥤ D} (af : Lf ⊣ Rf)
    {Lfg : C ⥤ E} {Rfg : E ⥤ C} (afg : Lfg ⊣ Rfg)
    (δ : Rf ⋙ Rg ≅ Rfg) (P : C') (Q : E')
    (m : eX.functor.obj (Lf.obj (eY.inverse.obj
      (eY.functor.obj (Lg.obj (eZ.inverse.obj P))))) ⟶ Q) :
    let A := ((eZ.symm.toAdjunction.comp afg).comp eX.toAdjunction)
    let B := ((eZ.symm.toAdjunction.comp ag).comp eY.toAdjunction).comp
      ((eY.symm.toAdjunction.comp af).comp eX.toAdjunction)
    let c := Adjunction.leftAdjointUniq afg ((ag.comp af).ofNatIsoRight δ)
    A.homEquiv _ _
      (eX.functor.map (c.hom.app (eZ.inverse.obj P)) ≫
        eX.functor.map (Lf.map (eY.unitIso.hom.app
          (Lg.obj (eZ.inverse.obj P)))) ≫ m) =
    B.homEquiv _ _ m ≫
      eZ.functor.map (Rg.map (eY.unitIso.inv.app (Rf.obj (eX.inverse.obj Q)))) ≫
      eZ.functor.map (δ.hom.app (eX.inverse.obj Q)) := by
  dsimp only
  let n := eX.toAdjunction.homEquiv _ _ m
  let b := af.homEquiv _ _ n
  let v := eY.toAdjunction.homEquiv _ _
    (eY.symm.toAdjunction.homEquiv _ _ b)
  simp only [Adjunction.comp_homEquiv]
  change (eZ.symm.toAdjunction.homEquiv _ _)
      ((afg.homEquiv _ _) ((eX.toAdjunction.homEquiv _ _)
        (eX.functor.map ((Adjunction.leftAdjointUniq afg
            ((ag.comp af).ofNatIsoRight δ)).hom.app _) ≫
          eX.functor.map (Lf.map (eY.unitIso.hom.app _)) ≫ m))) =
    (eZ.symm.toAdjunction.homEquiv _ _) ((ag.homEquiv _ _) v) ≫
      eZ.functor.map (Rg.map (eY.unitIso.inv.app _)) ≫
      eZ.functor.map (δ.hom.app _)
  erw [eX.toAdjunction.homEquiv_naturality_left,
    eX.toAdjunction.homEquiv_naturality_left,
    comparisonUniqHomEquiv,
    Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.comp_homEquiv]
  change (eZ.symm.toAdjunction.homEquiv _ _)
      ((ag.homEquiv _ _) ((af.homEquiv _ _)
        (Lf.map (eY.unitIso.hom.app _) ≫ n)) ≫ δ.hom.app _) =
    (eZ.symm.toAdjunction.homEquiv _ _) ((ag.homEquiv _ _) v) ≫
      eZ.functor.map (Rg.map (eY.unitIso.inv.app _)) ≫
      eZ.functor.map (δ.hom.app _)
  conv_rhs => erw [← Category.assoc]
  erw [af.homEquiv_naturality_left,
    ← eZ.symm.toAdjunction.homEquiv_naturality_right,
    ← eZ.symm.toAdjunction.homEquiv_naturality_right,
    ← ag.homEquiv_naturality_right]
  exact congrArg (fun t ↦ (eZ.symm.toAdjunction.homEquiv _ _)
    ((ag.homEquiv _ _) t ≫ δ.hom.app _))
      (cancelEquivalenceHomEquiv eY b).symm

/-- The explicit geometric composition comparison: reassociate the functors,
cancel the intermediate site equivalence, then use the fixed spaces inverse
image comparison. -/
def smallSpacesInverseCompIso {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallSpacesTransportTopos g).inverseImage ⋙
        (smallSpacesTransportTopos f).inverseImage ≅
      (smallSpacesTransportTopos (f ≫ g)).inverseImage :=
  let E := (EtaleTopos.siteEquivalence Z).inverse
  let P := (spacesRingedToposHom g).toTopos.inverseImage
  let R := (EtaleTopos.siteEquivalence Y).functor
  let D := (EtaleTopos.siteEquivalence Y).inverse
  let Q := (spacesRingedToposHom f).toTopos.inverseImage
  let T := (EtaleTopos.siteEquivalence X).functor
  Functor.associator E (P ⋙ R) (D ⋙ Q ⋙ T) ≪≫
    Functor.isoWhiskerLeft E (Functor.associator P R (D ⋙ Q ⋙ T)) ≪≫
    Functor.isoWhiskerLeft (E ⋙ P)
      (Functor.associator R D (Q ⋙ T) ≪≫
        Functor.isoWhiskerRight (EtaleTopos.siteEquivalence Y).unitIso.symm (Q ⋙ T) ≪≫
        Functor.leftUnitor (Q ⋙ T)) ≪≫
    Functor.isoWhiskerLeft E
      (Functor.associator P Q T ≪≫
        Functor.isoWhiskerRight (Thickening.inverseImageCompIso f g).symm T)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Component formula for expanding one transported inverse image into two. -/
theorem smallSpacesInverseCompIso_inv_app {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (F : Sheaf (smallEtaleTopology Z) (Type u)) :
    (smallSpacesInverseCompIso f g).inv.app F =
      (EtaleTopos.siteEquivalence X).functor.map
        ((Thickening.inverseImageCompIso f g).hom.app
          ((EtaleTopos.siteEquivalence Z).inverse.obj F)) ≫
      (EtaleTopos.siteEquivalence X).functor.map
        ((spacesRingedToposHom f).toTopos.inverseImage.map
          ((EtaleTopos.siteEquivalence Y).unitIso.hom.app
            ((spacesRingedToposHom g).toTopos.inverseImage.obj
              ((EtaleTopos.siteEquivalence Z).inverse.obj F)))) := by
  simp only [smallSpacesInverseCompIso, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Functor.leftUnitor_inv_app, Category.id_comp, Category.comp_id,
    Category.assoc, Functor.comp_map, Functor.comp_obj]
  all_goals
    repeat first
    | erw [Category.id_comp]
    | erw [Category.comp_id]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The displayed geometric comparison is the mate of the fixed direct-image
composition, for the actual transported adjunctions. -/
theorem smallSpacesInverseCompIso_inv_conjugate {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv
      ((smallSpacesTransportTopos g).adjunction.comp
        (smallSpacesTransportTopos f).adjunction)
      (smallSpacesTransportTopos (f ≫ g)).adjunction
      (smallSpacesInverseCompIso f g).inv =
      (smallSpacesTransportPushforwardCompIso f g).hom := by
  apply NatTrans.ext
  funext Q
  apply (((smallSpacesTransportTopos (f ≫ g)).adjunction.homEquiv _ _).symm).injective
  erw [Adjunction.homEquiv_counit, conjugateEquiv_counit]
  apply ((smallSpacesTransportTopos (f ≫ g)).adjunction.homEquiv _ _).injective
  conv_rhs => erw [Equiv.apply_symm_apply]
  let B := (smallSpacesTransportTopos g).adjunction.comp
    (smallSpacesTransportTopos f).adjunction
  have h := transportedCompExpansionHomEquiv
    (EtaleTopos.siteEquivalence Z) (EtaleTopos.siteEquivalence Y)
    (EtaleTopos.siteEquivalence X)
    (spacesRingedToposHom g).toTopos.adjunction
    (spacesRingedToposHom f).toTopos.adjunction
    (spacesRingedToposHom (f ≫ g)).toTopos.adjunction
    (spacesEtalePushforwardCompIso f g)
    (((smallSpacesTransportTopos f).pushforward ⋙
      (smallSpacesTransportTopos g).pushforward).obj Q) Q
    (B.counit.app Q)
  have hu : B.homEquiv _ _ (B.counit.app Q) = 𝟙 _ := by
    erw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
  change _ = B.homEquiv _ _ (B.counit.app Q) ≫ _ ≫ _ at h
  conv at h =>
    rhs
    erw [hu, Category.id_comp]
  have hl := smallSpacesInverseCompIso_inv_app f g
    (((smallSpacesTransportTopos f).pushforward ⋙
      (smallSpacesTransportTopos g).pushforward).obj Q)
  have hr := smallSpacesTransportPushforwardCompIso_hom_app f g Q
  exact (congrArg (fun k ↦
    ((smallSpacesTransportTopos (f ≫ g)).adjunction.homEquiv _ _) (k ≫ B.counit.app Q)) hl).trans
      (h.trans hr.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Both constructions use the same specified mate. -/
theorem smallSpacesTransportInverseCompIso_eq {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallSpacesTransportInverseCompIso f g = smallSpacesInverseCompIso f g := by
  apply Iso.ext_inv
  apply (conjugateEquiv
    ((smallSpacesTransportTopos g).adjunction.comp
      (smallSpacesTransportTopos f).adjunction)
    (smallSpacesTransportTopos (f ≫ g)).adjunction).injective
  rw [smallSpacesInverseCompIso_inv_conjugate]
  exact Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Composition of the fixed small/spaces inverse-image comparisons.  The
statement retains the actual spaces composition, intermediate site cancellation,
and associators; no coherence square is assumed. -/
theorem smallSpacesInverseIso_comp {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let E := (EtaleTopos.siteEquivalence Z).inverse
    let P := (spacesRingedToposHom g).toTopos.inverseImage
    let R := (EtaleTopos.siteEquivalence Y).functor
    let D := (EtaleTopos.siteEquivalence Y).inverse
    let Q := (spacesRingedToposHom f).toTopos.inverseImage
    let T := (EtaleTopos.siteEquivalence X).functor
    Functor.isoWhiskerLeft (smallSpacesTransportTopos g).inverseImage
        (smallSpacesInverseIso f) ≪≫
      Functor.isoWhiskerRight (smallSpacesInverseIso g) (morphismOfTopoi f).inverseImage ≪≫
      SquareZeroExtension.inverseImageCompIso f g =
    (Functor.associator E (P ⋙ R) (D ⋙ Q ⋙ T) ≪≫
      Functor.isoWhiskerLeft E (Functor.associator P R (D ⋙ Q ⋙ T)) ≪≫
      Functor.isoWhiskerLeft (E ⋙ P)
        (Functor.associator R D (Q ⋙ T) ≪≫
          Functor.isoWhiskerRight (EtaleTopos.siteEquivalence Y).unitIso.symm (Q ⋙ T) ≪≫
          Functor.leftUnitor (Q ⋙ T)) ≪≫
      Functor.isoWhiskerLeft E
        (Functor.associator P Q T ≪≫
          Functor.isoWhiskerRight (Thickening.inverseImageCompIso f g).symm T)) ≪≫
      smallSpacesInverseIso (f ≫ g) := by
  change _ = smallSpacesInverseCompIso f g ≪≫ smallSpacesInverseIso (f ≫ g)
  rw [← smallSpacesTransportInverseCompIso_eq]
  exact smallSpacesInverseIso_comp_mate f g

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The reverse component formula for every type-valued sheaf. -/
theorem smallSpacesInverseIso_comp_inv_app {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (F : Sheaf (smallEtaleTopology Z) (Type u)) :
    (smallSpacesInverseIso (f ≫ g)).inv.app F ≫
        (smallSpacesInverseCompIso f g).inv.app F =
      (SquareZeroExtension.inverseImageCompIso f g).inv.app F ≫
        (morphismOfTopoi f).inverseImage.map ((smallSpacesInverseIso g).inv.app F) ≫
        (smallSpacesInverseIso f).inv.app ((smallSpacesTransportTopos g).inverseImage.obj F) := by
  have h := congr_app (congrArg Iso.inv (smallSpacesInverseIso_comp_mate f g)) F
  rw [smallSpacesTransportInverseCompIso_eq] at h
  simpa only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.assoc] using h.symm

/-- Specialization of the same mate composition to the underlying sheaf of an
arbitrary small-site ring sheaf. -/
theorem smallSpacesInverseIso_comp_forgetRing {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (R : Sheaf (smallEtaleTopology Z) RingCat.{u}) :
    let F := (sheafCompose (smallEtaleTopology Z) (forget RingCat.{u})).obj R
    (smallSpacesInverseIso (f ≫ g)).inv.app F ≫
        (smallSpacesInverseCompIso f g).inv.app F =
      (SquareZeroExtension.inverseImageCompIso f g).inv.app F ≫
        (morphismOfTopoi f).inverseImage.map ((smallSpacesInverseIso g).inv.app F) ≫
        (smallSpacesInverseIso f).inv.app ((smallSpacesTransportTopos g).inverseImage.obj F) :=
  smallSpacesInverseIso_comp_inv_app f g _

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The composite structure-ring specialization uses exactly the reverse
factors of `restrictInverseImageTypeInv`, with its geometric mate expanded by
the proved two-step law. -/
theorem restrictInverseImageTypeInv_comp {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let F := (sheafCompose (smallEtaleTopology Z) (forget RingCat.{u})).obj
      (structureSheaf Z)
    restrictInverseImageTypeInv (f ≫ g) =
      inverseImageForgetAddInv (f ≫ g) (smallStructureAdd Z) ≫
      (SquareZeroExtension.inverseImageCompIso f g).inv.app F ≫
      (morphismOfTopoi f).inverseImage.map ((smallSpacesInverseIso g).inv.app F) ≫
      (smallSpacesInverseIso f).inv.app ((smallSpacesTransportTopos g).inverseImage.obj F) ≫
      (smallSpacesInverseCompIso f g).hom.app F ≫
      (restrictSpacesType X).map ((spacesRingedToposHom (f ≫ g)).toTopos.inverseImage.map
        ((EtaleAdditive.ringExtensionForgetIso Z).inv.app (structureSheaf Z))) ≫
      (restrictSpacesType X).map
        ((spacesRingedToposHom (f ≫ g)).toTopos.ringInverseImageForgetIso.inv.app
          (spacesStructureSheaf Z)) := by
  dsimp only
  let F := (sheafCompose (smallEtaleTopology Z) (forget RingCat.{u})).obj
    (structureSheaf Z)
  let C := smallSpacesInverseCompIso f g
  let A := (SquareZeroExtension.inverseImageCompIso f g).inv.app F ≫
    (morphismOfTopoi f).inverseImage.map ((smallSpacesInverseIso g).inv.app F) ≫
    (smallSpacesInverseIso f).inv.app ((smallSpacesTransportTopos g).inverseImage.obj F)
  let P := inverseImageForgetAddInv (f ≫ g) (smallStructureAdd Z)
  let T₁ := (restrictSpacesType X).map
    ((spacesRingedToposHom (f ≫ g)).toTopos.inverseImage.map
      ((EtaleAdditive.ringExtensionForgetIso Z).inv.app (structureSheaf Z)))
  let T₂ := (restrictSpacesType X).map
    ((spacesRingedToposHom (f ≫ g)).toTopos.ringInverseImageForgetIso.inv.app
      (spacesStructureSheaf Z))
  have h₀ : (smallSpacesInverseIso (f ≫ g)).inv.app F ≫ C.inv.app F = A :=
    smallSpacesInverseIso_comp_inv_app f g F
  have h : (smallSpacesInverseIso (f ≫ g)).inv.app F = A ≫ C.hom.app F := by
    calc
      _ = ((smallSpacesInverseIso (f ≫ g)).inv.app F ≫ C.inv.app F) ≫ C.hom.app F := by
        erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      _ = A ≫ C.hom.app F := congrArg (fun k ↦ k ≫ C.hom.app F) h₀
  simpa only [P, A, T₁, T₂, C, F, restrictInverseImageTypeInv, smallStructureAdd,
    Category.assoc] using congrArg (fun k ↦ P ≫ k ≫ T₁ ≫ T₂) h

private theorem inverseCompForget_fromInternal {X : AlgebraicSpace S}
    {R T : Sheaf.InternalRing.RingObjects (spacesEtaleTopology X)} (φ : R ⟶ T) :
    (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        (Sheaf.InternalRing.fromInternal.map φ) =
      (Sheaf.InternalRing.RingObjects.forget (spacesEtaleTopology X)).map φ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The fixed ring composition lifts the actual type-valued composite comparison
for every ring sheaf, before any structure map or reduction is applied. -/
theorem spacesRingInverseImageComp_underlying {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : Sheaf (spacesEtaleTopology Z) RingCat.{u}) :
    (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        ((ringInverseImageCompAssocIso f g).hom.app A) =
      (Thickening.inverseImageCompIso f g).hom.app
        ((sheafCompose (spacesEtaleTopology Z) (forget RingCat.{u})).obj
          A) := by
  simp [ringInverseImageCompAssocIso, MorphismOfTopoiIn.ringInverseImageNatIso,
    MorphismOfTopoiIn.internalRingInverseImageNatIso,
    MorphismOfTopoiIn.ringInverseImageCompIso,
    MorphismOfTopoiIn.internalRingInverseImageCompIso,
    Functor.mapRingOfFiniteProductsCompIso, Functor.mapRingBraidedIso,
    Functor.mapRingCompIso, Functor.mapRingOfFiniteProductsNatIso,
    Functor.mapRingNatIso, LeftExactAdjunction.compInverseImageIso,
    inverseCompForget_fromInternal, Sheaf.InternalRing.RingObjects.forget,
    Sheaf.InternalRing.toInternalForgetIso, Sheaf.InternalRing.fromInternalForgetIso,
    MorphismOfTopoiIn.internalRingInverseImageForgetIso,
    Functor.mapRingOfFiniteProductsForgetIso, Functor.mapRingNatTrans,
    Functor.MapRing.natApp, Functor.MapRing.compAppIso, Functor.MapRing.compHom,
    Sheaf.InternalRing.fromToIso, Sheaf.InternalRing.Comparison.fromToAppIso,
    Sheaf.InternalRing.Comparison.fromToInv,
    MorphismOfTopoiIn.ringInverseImage, MorphismOfTopoiIn.internalRingInverseImage,
    Functor.mapRingOfFiniteProducts, Functor.mapRing, Functor.mapRingMap,
    CategoryTheory.Functor.map_id]
  all_goals dsimp only [Sheaf.InternalRing.RingObjects.hom]
  all_goals
    repeat first
    | erw [CategoryTheory.Functor.map_id]
    | erw [Category.id_comp]
    | erw [Category.comp_id]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Forgetting the fixed ring-valued composition comparison agrees with the
fixed type-valued comparison through the specified forgetting isomorphisms. -/
theorem spacesRingInverseImageComp_forget {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (A : Sheaf (spacesEtaleTopology Z) RingCat.{u}) :
    (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        ((ringInverseImageCompAssocIso f g).hom.app A) ≫
      (spacesRingedToposHom f).toTopos.ringInverseImageForgetIso.hom.app
        ((spacesRingedToposHom g).toTopos.ringInverseImage.obj A) ≫
      (spacesRingedToposHom f).toTopos.inverseImage.map
        ((spacesRingedToposHom g).toTopos.ringInverseImageForgetIso.hom.app A) =
    (spacesRingedToposHom (f ≫ g)).toTopos.ringInverseImageForgetIso.hom.app A ≫
      (Thickening.inverseImageCompIso f g).hom.app
        ((sheafCompose (spacesEtaleTopology Z) (forget RingCat.{u})).obj A) := by
  change _ ≫ (spacesRingedToposHom f).toTopos.inverseImage.map (𝟙 _) ≫
      (spacesRingedToposHom f).toTopos.inverseImage.map
        ((spacesRingedToposHom g).toTopos.inverseImage.map (𝟙 _)) =
    (spacesRingedToposHom (f ≫ g)).toTopos.inverseImage.map (𝟙 _) ≫ _
  repeat erw [CategoryTheory.Functor.map_id]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact spacesRingInverseImageComp_underlying f g A

/-- The type-valued map underlying a specified module map to the structure
module. This keeps the two forgetful identifications fixed. -/
def moduleToStructureType {Y : AlgebraicSpace S} (M : Y.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf Y)) :
    (ToInternal.underlying (structureSheaf Y)).obj M ⟶
      (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj
        (structureSheaf Y) :=
  (toSheafUnderlyingIso Y M).inv ≫
    (EtaleAdditive.ForgetComparison.forgetAdd Y).map
      ((SheafOfModules.toSheaf (structureSheaf Y)).map h ≫
        (unitToForgetAddIso Y).hom)

/-- The geometric part of the reverse small/spaces structure-ring comparison.
All three factors are specified comparisons, with their explicit inverses. -/
def inverseImageToRestrictedRingType {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (morphismOfTopoi f).inverseImage.obj
      ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj
        (structureSheaf Y)) ⟶
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj
      ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
        (inverseImageBaseSheaf f))) :=
  (smallSpacesInverseIso f).inv.app
      ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj
        (structureSheaf Y)) ≫
    (restrictSpacesType X).map ((spacesRingedToposHom f).toTopos.inverseImage.map
      ((EtaleAdditive.ringExtensionForgetIso Y).inv.app (structureSheaf Y))) ≫
    (restrictSpacesType X).map
      ((spacesRingedToposHom f).toTopos.ringInverseImageForgetIso.inv.app
        (spacesStructureSheaf Y))

set_option backward.isDefEq.respectTransparency false in
/-- Cancel only the additive-forgetting comparison; the geometric comparison
and the specified module-to-ring map remain visible. -/
theorem moduleInverseImageToRestrictedRing_factor {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (M : Y.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf Y)) :
    moduleInverseImageToRestrictedRing f M h =
      ((ringedToposHom f).toTopos.moduleInverseImageForgetIso
        (structureSheaf Y)).hom.app M ≫
      (morphismOfTopoi f).inverseImage.map (moduleToStructureType M h) ≫
      inverseImageToRestrictedRingType f := by
  unfold moduleInverseImageToRestrictedRing restrictInverseImageTypeInv
  simp only [Category.assoc]
  rw [← Category.assoc (inverseImageForgetAddHom f (smallStructureAdd Y))
    (inverseImageForgetAddInv f (smallStructureAdd Y)),
    inverseImageForgetAdd_hom_inv_id, Category.id_comp]
  rfl

/-- The two successive geometric inverse images of the given module-to-ring
map. The middle site cancellation and the actual composite comparison are
retained, so this formula uses the fixed mate, rather than an arbitrary iso. -/
def moduleInverseImageToRestrictedRingTwoStep {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf Z)) :
    (ToInternal.underlying ((ringedToposHom (f ≫ g)).toTopos.ringInverseImage.obj
      (structureSheaf Z))).obj
      (((ringedToposHom (f ≫ g)).toTopos.moduleInverseImage
        (structureSheaf Z)).obj M) ⟶
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj
      ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
        (inverseImageBaseSheaf (f ≫ g)))) :=
  let F := (sheafCompose (smallEtaleTopology Z) (forget RingCat.{u})).obj
    (structureSheaf Z)
  ((ringedToposHom (f ≫ g)).toTopos.moduleInverseImageForgetIso
      (structureSheaf Z)).hom.app M ≫
    (SquareZeroExtension.inverseImageCompIso f g).inv.app
      ((ToInternal.underlying (structureSheaf Z)).obj M) ≫
    (morphismOfTopoi f).inverseImage.map
      ((morphismOfTopoi g).inverseImage.map (moduleToStructureType M h)) ≫
    (morphismOfTopoi f).inverseImage.map ((smallSpacesInverseIso g).inv.app F) ≫
    (smallSpacesInverseIso f).inv.app ((smallSpacesTransportTopos g).inverseImage.obj F) ≫
    (smallSpacesInverseCompIso f g).hom.app F ≫
    (restrictSpacesType X).map ((spacesRingedToposHom (f ≫ g)).toTopos.inverseImage.map
      ((EtaleAdditive.ringExtensionForgetIso Z).inv.app (structureSheaf Z))) ≫
    (restrictSpacesType X).map
      ((spacesRingedToposHom (f ≫ g)).toTopos.ringInverseImageForgetIso.inv.app
        (spacesStructureSheaf Z))

set_option backward.isDefEq.respectTransparency false in
/-- One inverse image and two successive inverse images give the same
unreduced coefficient map, by the fixed small/spaces mate composition law. -/
theorem moduleInverseImageToRestrictedRing_comp {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf Z)) :
    moduleInverseImageToRestrictedRing (f ≫ g) M h =
      moduleInverseImageToRestrictedRingTwoStep f g M h := by
  let F := (sheafCompose (smallEtaleTopology Z) (forget RingCat.{u})).obj
    (structureSheaf Z)
  let C := smallSpacesInverseCompIso f g
  let A := (SquareZeroExtension.inverseImageCompIso f g).inv.app F ≫
    (morphismOfTopoi f).inverseImage.map ((smallSpacesInverseIso g).inv.app F) ≫
    (smallSpacesInverseIso f).inv.app ((smallSpacesTransportTopos g).inverseImage.obj F)
  have hm : (smallSpacesInverseIso (f ≫ g)).inv.app F = A ≫ C.hom.app F := by
    have hm₀ := smallSpacesInverseIso_comp_inv_app f g F
    calc
      _ = ((smallSpacesInverseIso (f ≫ g)).inv.app F ≫ C.inv.app F) ≫
          C.hom.app F := by
        erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      _ = A ≫ C.hom.app F := congrArg (fun k ↦ k ≫ C.hom.app F) hm₀
  let k := moduleToStructureType M h
  have hn := (SquareZeroExtension.inverseImageCompIso f g).inv.naturality k
  rw [moduleInverseImageToRestrictedRing_factor]
  unfold inverseImageToRestrictedRingType
  change _ ≫ _ ≫ (smallSpacesInverseIso (f ≫ g)).inv.app F ≫ _ ≫ _ = _
  rw [hm]
  simpa only [moduleInverseImageToRestrictedRingTwoStep, F, A, C, k,
    Category.assoc, Functor.comp_map] using
    congrArg (fun q ↦
      ((ringedToposHom (f ≫ g)).toTopos.moduleInverseImageForgetIso
        (structureSheaf Z)).hom.app M ≫ q ≫
      (morphismOfTopoi f).inverseImage.map ((smallSpacesInverseIso g).inv.app F) ≫
      (smallSpacesInverseIso f).inv.app ((smallSpacesTransportTopos g).inverseImage.obj F) ≫
      C.hom.app F ≫
      (restrictSpacesType X).map ((spacesRingedToposHom (f ≫ g)).toTopos.inverseImage.map
        ((EtaleAdditive.ringExtensionForgetIso Z).inv.app (structureSheaf Z))) ≫
      (restrictSpacesType X).map
        ((spacesRingedToposHom (f ≫ g)).toTopos.ringInverseImageForgetIso.inv.app
          (spacesStructureSheaf Z))) hn

/-- Underlying source of a module inverse image, used solely to state equality
transport without unfolding the module construction in section formulas. -/
abbrev moduleInverseImageType {X Y : AlgebraicSpace S} (f : X ⟶ Y) (M : Y.Modules) :=
  (ToInternal.underlying ((ringedToposHom f).toTopos.ringInverseImage.obj
    (structureSheaf Y))).obj
    (((ringedToposHom f).toTopos.moduleInverseImage (structureSheaf Y)).obj M)

/-- The component map of the coefficient identity, before evaluating a section. -/
theorem moduleInverseImageToRestrictedRing_comp_app_hom {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf Z))
    (U : (smallEtaleSite X)ᵒᵖ) :
    (moduleInverseImageToRestrictedRing (f ≫ g) M h).hom.app U =
      (moduleInverseImageToRestrictedRingTwoStep f g M h).hom.app U := by
  exact congrArg (fun k ↦ k.hom.app U)
    (moduleInverseImageToRestrictedRing_comp f g M h)

/-- Evaluation of the one-step/two-step coefficient identity at a section. -/
theorem moduleInverseImageToRestrictedRing_comp_app {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf Z))
    (U : (smallEtaleSite X)ᵒᵖ)
    (m : (moduleInverseImageType (f ≫ g) M).obj.obj U) :
    (moduleInverseImageToRestrictedRing (f ≫ g) M h).hom.app U m =
      (moduleInverseImageToRestrictedRingTwoStep f g M h).hom.app U m := by
  exact congrArg (fun k ↦ k.hom.app U m)
    (moduleInverseImageToRestrictedRing_comp f g M h)

/-- Evaluate naturality before substituting a potentially large coefficient
map. This keeps elaboration independent of the implementation of either map. -/
private theorem coefficientMap_restrict_of_eq {C : Type*} [Category C]
    {J : GrothendieckTopology C} {A B : Sheaf J (Type u)}
    (p q : A ⟶ B) (hp : p = q) {U V : Cᵒᵖ} (a : U ⟶ V)
    (m : A.obj.obj U) :
    q.hom.app V (A.obj.map a m) = B.obj.map a (p.hom.app U m) := by
  have hn := CategoryTheory.NatTrans.naturality_apply q.hom a m
  have he : p.hom.app U m = q.hom.app U m :=
    congrArg (fun r : A ⟶ B ↦ r.hom.app U m) hp
  exact hn.trans (congrArg (fun x ↦ B.obj.map a x) he.symm)

/-- Restriction of the same composite morphism, without unfolding any
inverse-image functor or its section data. -/
theorem moduleInverseImageToRestrictedRing_comp_restrict {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf Z))
    {U V : (smallEtaleSite X)ᵒᵖ} (a : U ⟶ V)
    (m : (moduleInverseImageType (f ≫ g) M).obj.obj U) :
    (moduleInverseImageToRestrictedRingTwoStep f g M h).hom.app V
        ((moduleInverseImageType (f ≫ g) M).obj.map a m) =
      ((EtaleAdditive.ForgetComparison.forgetAdd X).obj
        ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
          (inverseImageBaseSheaf (f ≫ g))))).obj.map a
        ((moduleInverseImageToRestrictedRing (f ≫ g) M h).hom.app U m) := by
  let A := moduleInverseImageType (f ≫ g) M
  let B := (EtaleAdditive.ForgetComparison.forgetAdd X).obj
    ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
      (inverseImageBaseSheaf (f ≫ g))))
  let p : A ⟶ B := moduleInverseImageToRestrictedRing (f ≫ g) M h
  let q : A ⟶ B := moduleInverseImageToRestrictedRingTwoStep f g M h
  let T : Prop := q.hom.app V (A.obj.map a m) = B.obj.map a (p.hom.app U m)
  with_reducible
    change T
    exact coefficientMap_restrict_of_eq (C := smallEtaleSite X)
      (J := smallEtaleTopology X) (A := A) (B := B) p q
      (moduleInverseImageToRestrictedRing_comp f g M h) a m

/-- The unreduced two-step coefficient map into `i⁻¹ 𝒪_{X'}`. Equality transport
uses `w`; the last map is the inverse image of the specified structure map of
`g`. There is no reduction to `𝒪_X` in this construction. -/
def moduleInverseImageToClosedRingTwoStep {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    (M : B.Modules) (h : M ⟶ SheafOfModules.unit (structureSheaf B)) :
    moduleInverseImageType s M ⟶
      (EtaleAdditive.ForgetComparison.forgetAdd X).obj
        ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
          (closedStructureSheaf i))) :=
  eqToHom (congrArg (fun a : X ⟶ B ↦ moduleInverseImageType a M) w.symm) ≫
    moduleInverseImageToRestrictedRingTwoStep i g M h ≫
    (restrictSpacesType X).map
      ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        ((ringInverseImageCompAssocIso i g).hom.app (spacesStructureSheaf B) ≫
          (spacesRingedToposHom i).toTopos.ringInverseImage.map
            (spacesRingedToposHom g).structureMap))

set_option backward.isDefEq.respectTransparency false in
/-- The unreduced coefficient square for any specified factorization `w`.
In particular `s` may itself be `f ≫ t`. No commutation conclusion is an input. -/
theorem moduleInverseImageToRestrictedRing_closedAlgebraMap
    {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    (M : B.Modules) (h : M ⟶ SheafOfModules.unit (structureSheaf B)) :
    moduleInverseImageToRestrictedRing s M h ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map (closedAlgebraMapAdd i s g w) =
        moduleInverseImageToClosedRingTwoStep i g s w M h := by
  subst s
  rw [moduleInverseImageToRestrictedRing_comp]
  unfold moduleInverseImageToClosedRingTwoStep closedAlgebraMapAdd closedAlgebraMap
  simp only [eqToHom_refl, Category.id_comp]
  rfl

/-- The unreduced square on component maps. -/
theorem moduleInverseImageToRestrictedRing_closedAlgebraMap_app_hom
    {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    (M : B.Modules) (h : M ⟶ SheafOfModules.unit (structureSheaf B))
    (U : (smallEtaleSite X)ᵒᵖ) :
    (moduleInverseImageToRestrictedRing s M h ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        (closedAlgebraMapAdd i s g w)).hom.app U =
      (moduleInverseImageToClosedRingTwoStep i g s w M h).hom.app U := by
  exact congrArg (fun k ↦ k.hom.app U)
    (moduleInverseImageToRestrictedRing_closedAlgebraMap i g s w M h)

/-- Sectionwise form of the same unreduced square, obtained from its morphism
equality by evaluation. -/
theorem moduleInverseImageToRestrictedRing_closedAlgebraMap_app
    {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    (M : B.Modules) (h : M ⟶ SheafOfModules.unit (structureSheaf B))
    (U : (smallEtaleSite X)ᵒᵖ) (m : (moduleInverseImageType s M).obj.obj U) :
    (moduleInverseImageToRestrictedRing s M h ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        (closedAlgebraMapAdd i s g w)).hom.app U m =
      (moduleInverseImageToClosedRingTwoStep i g s w M h).hom.app U m := by
  exact congrArg (fun k ↦ k.hom.app U m)
    (moduleInverseImageToRestrictedRing_closedAlgebraMap i g s w M h)

/-- Restriction of the unreduced two-step coefficient map is its naturality
square. The proof uses the named sheaf morphism, without expanding its factors. -/
theorem moduleInverseImageToRestrictedRing_closedAlgebraMap_restrict
    {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    (M : B.Modules) (h : M ⟶ SheafOfModules.unit (structureSheaf B))
    {U V : (smallEtaleSite X)ᵒᵖ} (a : U ⟶ V)
    (m : (moduleInverseImageType s M).obj.obj U) :
    ((moduleInverseImageToClosedRingTwoStep i g s w M h).hom.app V)
        ((moduleInverseImageType s M).obj.map a m) =
      ((EtaleAdditive.ForgetComparison.forgetAdd X).obj
        ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
          (closedStructureSheaf i)))).obj.map a
        ((moduleInverseImageToRestrictedRing s M h ≫
          (EtaleAdditive.ForgetComparison.forgetAdd X).map
            (closedAlgebraMapAdd i s g w)).hom.app U m) := by
  let A := moduleInverseImageType s M
  let B := (EtaleAdditive.ForgetComparison.forgetAdd X).obj
    ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
      (closedStructureSheaf i)))
  let p : A ⟶ B := moduleInverseImageToRestrictedRing s M h ≫
    (EtaleAdditive.ForgetComparison.forgetAdd X).map (closedAlgebraMapAdd i s g w)
  let q : A ⟶ B := moduleInverseImageToClosedRingTwoStep i g s w M h
  let T : Prop := q.hom.app V (A.obj.map a m) = B.obj.map a (p.hom.app U m)
  with_reducible
    change T
    exact coefficientMap_restrict_of_eq (C := smallEtaleSite X)
      (J := smallEtaleTopology X) (A := A) (B := B) p q
      (moduleInverseImageToRestrictedRing_closedAlgebraMap i g s w M h) a m

/-- Forgetting the lifted inverse-image mate recovers the canonical Type mate
for the same specified direct-image comparison. -/
theorem smallSpacesInverseRingLiftIso_forget
    {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology Y) RingCat.{u}) :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        ((smallSpacesInverseRingLiftIso a).hom.app R) ≫
      (morphismOfTopoi a).ringInverseImageForgetIso.hom.app R =
      EtaleRingedTopos.typeAdjunctionLeftAdjointUniqApp
        (morphismOfTopoi a) (smallSpacesComparisonTopos a)
        (smallSpacesPushforwardIso a)
        ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj R) := by
  exact EtaleRingedTopos.ringAdjunction_leftAdjointUniq_forget
    (morphismOfTopoi a) (smallSpacesComparisonTopos a) (smallSpacesPushforwardIso a) R

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The objectwise ring transport is natural: after faithful forgetting, its
two geometric factors are whiskerings of the fixed forgetful comparisons. -/
theorem smallSpacesRingTransportIso_hom_naturality
    {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    {R T : Sheaf (smallEtaleTopology Y) RingCat.{u}} (f : R ⟶ T) :
    (EtaleRingedTopos.ringRestriction X).map
        ((spacesRingedToposHom a).toTopos.ringInverseImage.map
          ((EtaleRingedTopos.ringExtension Y).map f)) ≫
      (smallSpacesRingTransportIso a T).hom =
    (smallSpacesRingTransportIso a R).hom ≫
      (smallSpacesTransportTopos a).ringInverseImage.map f := by
  let U := sheafCompose (smallEtaleTopology X) (forget RingCat.{u})
  let t :=
    Functor.isoWhiskerLeft (EtaleRingedTopos.ringExtension Y)
        (Functor.isoWhiskerRight
          (spacesRingedToposHom a).toTopos.ringInverseImageForgetIso
          (restrictSpacesType X)) ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerRight (EtaleAdditive.ringExtensionForgetIso Y)
          (spacesRingedToposHom a).toTopos.inverseImage)
        (restrictSpacesType X)
  have ht (P : Sheaf (smallEtaleTopology Y) RingCat.{u}) :
      U.map (smallSpacesRingTransportIso a P).hom = t.hom.app P := by
    have h := smallSpacesRingTransportIso_forget a P
    have hi := EtaleRingedTopos.ringTransport_inverse_forget_hom
      (smallSpacesTransportTopos a) P
    exact (Category.comp_id _).symm.trans
      ((congrArg (fun k ↦ U.map (smallSpacesRingTransportIso a P).hom ≫ k) hi).symm.trans h)
  apply U.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  rw [ht, ht]
  exact t.hom.naturality f

/-- Assemble the specified objectwise transport using its proved naturality. -/
def smallSpacesRingTransportNatIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    EtaleRingedTopos.ringExtension Y ⋙
        (spacesRingedToposHom a).toTopos.ringInverseImage ⋙
          EtaleRingedTopos.ringRestriction X ≅
      (smallSpacesTransportTopos a).ringInverseImage :=
  NatIso.ofComponents (smallSpacesRingTransportIso a)
    (fun f ↦ smallSpacesRingTransportIso_hom_naturality a f)

/-- The inverse-image endpoint comparison uses the actual extension and
restriction, and the associator relating the two fixed Type transports. -/
def smallSpacesInverseRingEndpointIso {X Y : AlgebraicSpace S} (a : X ⟶ Y) :
    EtaleRingedTopos.ringExtension Y ⋙
        (spacesRingedToposHom a).toTopos.ringInverseImage ⋙
          EtaleRingedTopos.ringRestriction X ≅
      smallSpacesRingInverse a :=
  smallSpacesRingTransportNatIso a ≪≫
    MorphismOfTopoiIn.ringInverseImageNatIso
      (f := smallSpacesTransportTopos a) (g := smallSpacesComparisonTopos a)
      (Functor.associator (EtaleTopos.siteEquivalence Y).inverse
        (spacesRingedToposHom a).toTopos.inverseImage
        (EtaleTopos.siteEquivalence X).functor).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Forgetting the endpoint retains its reconstruction comparison and gives
exactly the two geometric factors of `smallSpacesRingTransportIso_forget`. -/
theorem smallSpacesInverseRingEndpointIso_forget
    {X Y : AlgebraicSpace S} (a : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology Y) RingCat.{u}) :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        ((smallSpacesInverseRingEndpointIso a).hom.app R) ≫
      (smallSpacesComparisonTopos a).ringInverseImageForgetIso.hom.app R =
    (restrictSpacesType X).map
        ((spacesRingedToposHom a).toTopos.ringInverseImageForgetIso.hom.app
          ((EtaleRingedTopos.ringExtension Y).obj R)) ≫
      (restrictSpacesType X).map ((spacesRingedToposHom a).toTopos.inverseImage.map
        ((EtaleAdditive.ringExtensionForgetIso Y).hom.app R)) := by
  let e := (Functor.associator (EtaleTopos.siteEquivalence Y).inverse
    (spacesRingedToposHom a).toTopos.inverseImage
    (EtaleTopos.siteEquivalence X).functor).symm
  have he := EtaleRingedTopos.ringTransport_natIso_hom_forget
    (smallSpacesTransportTopos a) (smallSpacesComparisonTopos a) e R
  change (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
      ((smallSpacesRingTransportIso a R).hom ≫
        (MorphismOfTopoiIn.ringInverseImageNatIso
          (f := smallSpacesTransportTopos a) (g := smallSpacesComparisonTopos a) e).hom.app R) ≫
    (smallSpacesComparisonTopos a).ringInverseImageForgetIso.hom.app R = _
  rw [CategoryTheory.Functor.map_comp]
  have hc :
      (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
          ((MorphismOfTopoiIn.ringInverseImageNatIso
            (f := smallSpacesTransportTopos a) (g := smallSpacesComparisonTopos a) e).hom.app R) ≫
        (smallSpacesComparisonTopos a).ringInverseImageForgetIso.hom.app R =
      (smallSpacesTransportTopos a).ringInverseImageForgetIso.hom.app R := by
    rw [he]
    change (𝟙 _) ≫
      (smallSpacesComparisonTopos a).ringInverseImageForgetIso.hom.app R = _
    exact (Category.id_comp _).trans
      ((EtaleRingedTopos.ringTransport_inverse_forget_hom
        (smallSpacesComparisonTopos a) R).trans
          (EtaleRingedTopos.ringTransport_inverse_forget_hom
            (smallSpacesTransportTopos a) R).symm)
  exact (Category.assoc _ _ _).trans
    ((congrArg
      (fun k ↦ (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        (smallSpacesRingTransportIso a R).hom ≫ k) hc).trans
      (smallSpacesRingTransportIso_forget a R))

set_option maxRecDepth 4096 in
/-- Component form of the fixed inverse-image composition comparison. -/
theorem smallSpacesInverseIso_comp_hom_app {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (smallEtaleTopology Z) (Type u)) :
    let c : (morphismOfTopoi g).inverseImage ⋙
        (morphismOfTopoi f).inverseImage ≅
        (morphismOfTopoi (f ≫ g)).inverseImage :=
      (SquareZeroExtension.inverseImageCompIso f g)
    (smallSpacesInverseIso (f ≫ g)).hom.app P ≫ c.inv.app P =
      (restrictSpacesType X).map
          ((inverseImageCompIso f g).hom.app
            ((EtaleTopos.siteEquivalence Z).inverse.obj P)) ≫
        (Functor.associator (EtaleTopos.siteEquivalence Z).inverse
          (spacesRingedToposHom g).toTopos.inverseImage
          ((spacesRingedToposHom f).toTopos.inverseImage ⋙
            restrictSpacesType X)).hom.app P ≫
        (restrictSpacesType X).map
          ((spacesRingedToposHom f).toTopos.inverseImage.map
            ((EtaleTopos.siteEquivalence Y).unitIso.hom.app
              ((spacesRingedToposHom g).toTopos.inverseImage.obj
                ((EtaleTopos.siteEquivalence Z).inverse.obj P)))) ≫
        (smallSpacesInverseIso f).hom.app
          ((restrictSpacesType Y).obj
            ((spacesRingedToposHom g).toTopos.inverseImage.obj
              ((EtaleTopos.siteEquivalence Z).inverse.obj P))) ≫
        (morphismOfTopoi f).inverseImage.map
          ((smallSpacesInverseIso g).hom.app P) := by
  sorry

/-- Reverse component form of the fixed inverse-image composition comparison. -/
theorem smallSpacesInverseIso_inv_comp {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (smallEtaleTopology Z) (Type u)) :
    let c : (morphismOfTopoi g).inverseImage ⋙
        (morphismOfTopoi f).inverseImage ≅
        (morphismOfTopoi (f ≫ g)).inverseImage :=
      (SquareZeroExtension.inverseImageCompIso f g)
    (smallSpacesInverseIso (f ≫ g)).inv.app P ≫
        (restrictSpacesType X).map
          ((inverseImageCompIso f g).hom.app
            ((EtaleTopos.siteEquivalence Z).inverse.obj P)) =
      c.inv.app P ≫
      (morphismOfTopoi f).inverseImage.map
        ((smallSpacesInverseIso g).inv.app P) ≫
      (smallSpacesInverseIso f).inv.app
        ((restrictSpacesType Y).obj
          ((spacesRingedToposHom g).toTopos.inverseImage.obj
            ((EtaleTopos.siteEquivalence Z).inverse.obj P))) ≫
      (restrictSpacesType X).map
        ((spacesRingedToposHom f).toTopos.inverseImage.map
          ((EtaleTopos.siteEquivalence Y).unitIso.inv.app
            ((spacesRingedToposHom g).toTopos.inverseImage.obj
              ((EtaleTopos.siteEquivalence Z).inverse.obj P)))) := by
  sorry

/-- Ring-valued specialization of the fixed composition comparison. -/
theorem smallSpacesRingInverseComparison_comp_forget {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (R : Sheaf (smallEtaleTopology Z) RingCat.{u}) :
    let c : (morphismOfTopoi g).inverseImage ⋙
        (morphismOfTopoi f).inverseImage ≅
        (morphismOfTopoi (f ≫ g)).inverseImage :=
      (SquareZeroExtension.inverseImageCompIso f g)
    let P : Sheaf (smallEtaleTopology Z) (Type u) :=
      (sheafCompose (smallEtaleTopology Z) (forget RingCat.{u})).obj R
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        (smallSpacesRingInverseComparison (f ≫ g) R) ≫
      (morphismOfTopoi (f ≫ g)).ringInverseImageForgetIso.hom.app R ≫
      c.inv.app P =
      (restrictSpacesType X).map
        ((spacesRingedToposHom (f ≫ g)).toTopos.ringInverseImageForgetIso.hom.app
          ((EtaleRingedTopos.ringExtension Z).obj R)) ≫
      (restrictSpacesType X).map
        ((spacesRingedToposHom (f ≫ g)).toTopos.inverseImage.map
          ((EtaleAdditive.ringExtensionForgetIso Z).hom.app R)) ≫
      (restrictSpacesType X).map
        ((inverseImageCompIso f g).hom.app
          ((EtaleTopos.siteEquivalence Z).inverse.obj P)) ≫
      (restrictSpacesType X).map
        ((spacesRingedToposHom f).toTopos.inverseImage.map
          ((EtaleTopos.siteEquivalence Y).unitIso.hom.app
            ((spacesRingedToposHom g).toTopos.inverseImage.obj
              ((EtaleTopos.siteEquivalence Z).inverse.obj P)))) ≫
      (smallSpacesInverseIso f).hom.app
        ((restrictSpacesType Y).obj
          ((spacesRingedToposHom g).toTopos.inverseImage.obj
            ((EtaleTopos.siteEquivalence Z).inverse.obj P))) ≫
      (morphismOfTopoi f).inverseImage.map
        ((smallSpacesInverseIso g).hom.app P) := by
  sorry

/-- The fixed inverse factors commute with the ring structure map. -/
theorem restrictInverseImageTypeInv_map_structure {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let Rg : Sheaf (spacesEtaleTopology Y) RingCat.{u} :=
      (spacesRingedToposHom g).toTopos.ringInverseImage.obj
      (spacesStructureSheaf Z)
    let Pg : Sheaf (spacesEtaleTopology Y) (Type u) :=
      (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj Rg
    (smallSpacesInverseIso f).inv.app ((restrictSpacesType Y).obj Pg) ≫
      (restrictSpacesType X).map
        ((spacesRingedToposHom f).toTopos.inverseImage.map
          ((EtaleTopos.siteEquivalence Y).unitIso.inv.app Pg)) ≫
      (restrictSpacesType X).map
        ((spacesRingedToposHom f).toTopos.ringInverseImageForgetIso.inv.app Rg) ≫
      (restrictSpacesType X).map
        ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
          ((spacesRingedToposHom f).toTopos.ringInverseImage.map
            (spacesRingedToposHom g).structureMap)) =
      (morphismOfTopoi f).inverseImage.map
        ((EtaleAdditive.ForgetComparison.forgetAdd Y).map (smallClosedReduction g)) ≫
      inverseImageForgetAddHom f (smallStructureAdd Y) ≫
      restrictInverseImageTypeInv f := by
  sorry

/-- The four fixed inverse factors satisfy the two-step ring composition law. -/
theorem restrictInverseImageTypeInv_ringComp {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let c : (morphismOfTopoi g).inverseImage ⋙
        (morphismOfTopoi f).inverseImage ≅
        (morphismOfTopoi (f ≫ g)).inverseImage :=
      (SquareZeroExtension.inverseImageCompIso f g)
    let Rg : Sheaf (spacesEtaleTopology Y) RingCat.{u} :=
      (spacesRingedToposHom g).toTopos.ringInverseImage.obj
      (spacesStructureSheaf Z)
    let Pg : Sheaf (spacesEtaleTopology Y) (Type u) :=
      (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj Rg
    inverseImageForgetAddHom (f ≫ g) (smallStructureAdd Z) ≫
        restrictInverseImageTypeInv (f ≫ g) ≫
        (restrictSpacesType X).map
          ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
            ((ringInverseImageCompAssocIso f g).hom.app (spacesStructureSheaf Z))) =
      c.inv.app (EtaleRingedTopos.structureTypes Z) ≫
      (morphismOfTopoi f).inverseImage.map
        (inverseImageForgetAddHom g (smallStructureAdd Z) ≫
          restrictInverseImageTypeInv g) ≫
      (smallSpacesInverseIso f).inv.app ((restrictSpacesType Y).obj Pg) ≫
      (restrictSpacesType X).map
        ((spacesRingedToposHom f).toTopos.inverseImage.map
          ((EtaleTopos.siteEquivalence Y).unitIso.inv.app Pg)) ≫
      (restrictSpacesType X).map
        ((spacesRingedToposHom f).toTopos.ringInverseImageForgetIso.inv.app Rg) := by
  sorry

/-- The unreduced closed coefficient square for a factorization. -/
theorem restrictInverseImageTypeInv_closedAlgebraMap_comp
    {B X X' : AlgebraicSpace S} (i : X ⟶ X') (g : X' ⟶ B)
    (s : X ⟶ B) (w : i ≫ g = s) :
    let e : (morphismOfTopoi s).inverseImage ≅
        (morphismOfTopoi (i ≫ g)).inverseImage :=
      (eqToIso (congrArg (fun a : X ⟶ B ↦ (morphismOfTopoi a).inverseImage)
        w.symm))
    let c : (morphismOfTopoi g).inverseImage ⋙
        (morphismOfTopoi i).inverseImage ≅
        (morphismOfTopoi (i ≫ g)).inverseImage :=
      (SquareZeroExtension.inverseImageCompIso i g)
    inverseImageForgetAddHom s (smallStructureAdd B) ≫
        restrictInverseImageTypeInv s ≫
        (EtaleAdditive.ForgetComparison.forgetAdd X).map
          (closedAlgebraMapAdd i s g w) =
      e.hom.app (EtaleRingedTopos.structureTypes B) ≫
      c.inv.app (EtaleRingedTopos.structureTypes B) ≫
      (morphismOfTopoi i).inverseImage.map
        (inverseImageForgetAddHom g (smallStructureAdd B) ≫
          restrictInverseImageTypeInv g ≫
          (EtaleAdditive.ForgetComparison.forgetAdd X').map
            (smallClosedReduction g)) ≫
      inverseImageForgetAddHom i (smallStructureAdd X') ≫
      restrictInverseImageTypeInv i := by
  sorry

/-- Named composite coefficient square, retaining the unreduced target. -/
theorem moduleInverseImageToRestrictedRing_closedAlgebraMap_comp
    {B X X' : AlgebraicSpace S} (i : X ⟶ X') (g : X' ⟶ B)
    (s : X ⟶ B) (w : i ≫ g = s) (M : B.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf B)) :
    moduleInverseImageToRestrictedRing s M h ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        (closedAlgebraMapAdd i s g w) =
      moduleInverseImageToClosedRingTwoStep i g s w M h := by
  exact moduleInverseImageToRestrictedRing_closedAlgebraMap i g s w M h

theorem moduleInverseImageToRestrictedRing_closedAlgebraMap_comp_app
    {B X X' : AlgebraicSpace S} (i : X ⟶ X') (g : X' ⟶ B)
    (s : X ⟶ B) (w : i ≫ g = s) (M : B.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf B))
    (U : (smallEtaleSite X)ᵒᵖ) :
    (moduleInverseImageToRestrictedRing s M h ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        (closedAlgebraMapAdd i s g w)).hom.app U =
      (moduleInverseImageToClosedRingTwoStep i g s w M h).hom.app U := by
  exact moduleInverseImageToRestrictedRing_closedAlgebraMap_app_hom i g s w M h U

theorem moduleInverseImageToRestrictedRing_closedAlgebraMap_comp_apply
    {B X X' : AlgebraicSpace S} (i : X ⟶ X') (g : X' ⟶ B)
    (s : X ⟶ B) (w : i ≫ g = s) (M : B.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf B))
    (U : (smallEtaleSite X)ᵒᵖ)
    (m : (moduleInverseImageType s M).obj.obj U) :
    (moduleInverseImageToRestrictedRing s M h ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        (closedAlgebraMapAdd i s g w)).hom.app U m =
      (moduleInverseImageToClosedRingTwoStep i g s w M h).hom.app U m := by
  exact moduleInverseImageToRestrictedRing_closedAlgebraMap_app i g s w M h U m

theorem moduleInverseImageToRestrictedRing_closedAlgebraMap_comp_restrict
    {B X X' : AlgebraicSpace S} (i : X ⟶ X') (g : X' ⟶ B)
    (s : X ⟶ B) (w : i ≫ g = s) (M : B.Modules)
    (h : M ⟶ SheafOfModules.unit (structureSheaf B))
    {U V : (smallEtaleSite X)ᵒᵖ} (a : U ⟶ V)
    (m : (moduleInverseImageType s M).obj.obj U) :
    ((moduleInverseImageToClosedRingTwoStep i g s w M h).hom.app V)
        ((moduleInverseImageType s M).obj.map a m) =
      ((EtaleAdditive.ForgetComparison.forgetAdd X).obj
        ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
          (closedStructureSheaf i)))).obj.map a
        ((moduleInverseImageToRestrictedRing s M h ≫
          (EtaleAdditive.ForgetComparison.forgetAdd X).map
            (closedAlgebraMapAdd i s g w)).hom.app U m) := by
  exact moduleInverseImageToRestrictedRing_closedAlgebraMap_restrict i g s w M h a m

/-- The actual inverse-image unit, with the fixed module-forgetting comparison.
Its target is the underlying inverse-image module, before extension of scalars. -/
def moduleInverseImageUnit {X Y : AlgebraicSpace S} (f : X ⟶ Y) (M : Y.Modules) :
    (ToInternal.underlying (structureSheaf Y)).obj M ⟶
      (morphismOfTopoi f).pushforward.obj (moduleInverseImageType f M) :=
  (morphismOfTopoi f).adjunction.unit.app _ ≫
    (morphismOfTopoi f).pushforward.map
      (((ringedToposHom f).toTopos.moduleInverseImageForgetIso
        (structureSheaf Y)).inv.app M)

/-- Transport a module inclusion to the unreduced inverse-image ring, and
transpose it along the actual geometric adjunction. -/
def moduleToClosedRingUnit {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    (M : B.Modules) (h : M ⟶ SheafOfModules.unit (structureSheaf B)) :=
  moduleInverseImageUnit s M ≫ (morphismOfTopoi s).pushforward.map
    (moduleInverseImageToClosedRingTwoStep i g s w M h)

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion is transported by the inverse-image unit and the fixed
geometric ring comparison. In particular the target is not the closed fibre. -/
theorem moduleToClosedRingUnit_factor {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    (M : B.Modules) (h : M ⟶ SheafOfModules.unit (structureSheaf B)) :
    moduleToClosedRingUnit i g s w M h =
      moduleToStructureType M h ≫
      (morphismOfTopoi s).adjunction.unit.app _ ≫
      (morphismOfTopoi s).pushforward.map
        (inverseImageToRestrictedRingType s ≫
          (EtaleAdditive.ForgetComparison.forgetAdd X).map
            (closedAlgebraMapAdd i s g w)) := by
  unfold moduleToClosedRingUnit
  rw [← moduleInverseImageToRestrictedRing_closedAlgebraMap i g s w M h,
    moduleInverseImageToRestrictedRing_factor]
  simp only [moduleInverseImageUnit, Functor.map_comp, Category.assoc]
  rw [← Category.assoc
    ((morphismOfTopoi s).pushforward.map
      (((ringedToposHom s).toTopos.moduleInverseImageForgetIso
        (structureSheaf B)).inv.app M))
    ((morphismOfTopoi s).pushforward.map
      (((ringedToposHom s).toTopos.moduleInverseImageForgetIso
        (structureSheaf B)).hom.app M)),
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [(morphismOfTopoi s).adjunction.unit.naturality_assoc
    (moduleToStructureType M h)]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Naturality of the unreduced transposed comparison on actual sections. -/
theorem moduleToClosedRingUnit_restrict {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    (M : B.Modules) (h : M ⟶ SheafOfModules.unit (structureSheaf B))
    {U V : (smallEtaleSite B)ᵒᵖ} (a : U ⟶ V)
    (m : ((ToInternal.underlying (structureSheaf B)).obj M).obj.obj U) :
    let q := moduleToClosedRingUnit i g s w M h
    q.hom.app V (((ToInternal.underlying (structureSheaf B)).obj M).obj.map a m) =
      ((morphismOfTopoi s).pushforward.obj
        ((EtaleAdditive.ForgetComparison.forgetAdd X).obj
          ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj
            (closedStructureSheaf i))))).obj.map a (q.hom.app U m) := by
  exact CategoryTheory.NatTrans.naturality_apply
    (moduleToClosedRingUnit i g s w M h).hom a m

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition of the specified inclusion is computed before applying the
geometric unit or the unreduced ring comparison. -/
theorem moduleToStructureType_comp {B : AlgebraicSpace S} {M N : B.Modules}
    (k : M ⟶ N) (h : N ⟶ SheafOfModules.unit (structureSheaf B)) :
    moduleToStructureType M (k ≫ h) =
      (ToInternal.underlying (structureSheaf B)).map k ≫
        moduleToStructureType N h := by
  ext U x
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Naturality of the actual inverse-image unit in its module argument. -/
theorem moduleInverseImageUnit_naturality {X B : AlgebraicSpace S}
    (s : X ⟶ B) {M N : B.Modules} (k : M ⟶ N) :
    (ToInternal.underlying (structureSheaf B)).map k ≫
        moduleInverseImageUnit s N =
      moduleInverseImageUnit s M ≫ (morphismOfTopoi s).pushforward.map
        ((ToInternal.underlying
          ((ringedToposHom s).toTopos.ringInverseImage.obj (structureSheaf B))).map
          (((ringedToposHom s).toTopos.moduleInverseImage (structureSheaf B)).map k)) := by
  let U := ToInternal.underlying (structureSheaf B)
  let L := (morphismOfTopoi s).inverseImage
  let G := (morphismOfTopoi s).pushforward
  let e := (ringedToposHom s).toTopos.moduleInverseImageForgetIso (structureSheaf B)
  let q := Functor.whiskerLeft U (morphismOfTopoi s).adjunction.unit ≫
    (Functor.associator U L G).inv ≫ Functor.whiskerRight e.inv G
  simpa only [q, U, L, G, e, moduleInverseImageUnit, moduleInverseImageType,
    ToInternal.underlying, Functor.comp_map,
    Functor.id_map, Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc] using q.naturality k

set_option backward.isDefEq.respectTransparency false in
/-- Module naturality of the unreduced two-step map. Its endpoint remains
`i⁻¹ 𝒪`, with no passage to the closed fibre. -/
theorem moduleInverseImageToClosedRingTwoStep_comp {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    {M N : B.Modules} (k : M ⟶ N)
    (h : N ⟶ SheafOfModules.unit (structureSheaf B)) :
    moduleInverseImageToClosedRingTwoStep i g s w M (k ≫ h) =
      (ToInternal.underlying
          ((ringedToposHom s).toTopos.ringInverseImage.obj (structureSheaf B))).map
        (((ringedToposHom s).toTopos.moduleInverseImage (structureSheaf B)).map k) ≫
      moduleInverseImageToClosedRingTwoStep i g s w N h := by
  rw [← moduleInverseImageToRestrictedRing_closedAlgebraMap,
    ← moduleInverseImageToRestrictedRing_closedAlgebraMap,
    moduleInverseImageToRestrictedRing_factor,
    moduleInverseImageToRestrictedRing_factor, moduleToStructureType_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc _
    (((ringedToposHom s).toTopos.moduleInverseImageForgetIso
      (structureSheaf B)).hom.app N)]
  erw [((ringedToposHom s).toTopos.moduleInverseImageForgetIso
    (structureSheaf B)).hom.naturality k]
  simp only [Category.assoc, Functor.comp_map]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
/-- The same module naturality after transposition by the geometric unit.
Only the geometric factorization is assumed; the inclusion is precomposed
explicitly, so no equality of the desired comparison maps is a hypothesis. -/
theorem moduleToClosedRingUnit_comp {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (g : X' ⟶ B) (s : X ⟶ B) (w : i ≫ g = s)
    {M N : B.Modules} (k : M ⟶ N)
    (h : N ⟶ SheafOfModules.unit (structureSheaf B)) :
    moduleToClosedRingUnit i g s w M (k ≫ h) =
      (ToInternal.underlying (structureSheaf B)).map k ≫
        moduleToClosedRingUnit i g s w N h := by
  rw [moduleToClosedRingUnit_factor, moduleToClosedRingUnit_factor,
    moduleToStructureType_comp]
  simp only [Category.assoc]

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
