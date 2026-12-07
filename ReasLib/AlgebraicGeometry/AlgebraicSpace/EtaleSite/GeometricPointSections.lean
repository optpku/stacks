module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange

/-!
# Geometric-point stalks and global sections

The stalk functor at a geometric point of an algebraic space is naturally isomorphic
to geometric inverse image followed by global sections on its source-field spectrum.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.GrothendieckTopology.Point
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint

variable {S : Scheme.{u}} {X : AlgebraicSpace S} (xbar : GeometricPoint X)

/-- The identity geometric point of the source-field spectrum of a geometric point. -/
def idGeometricPoint : GeometricPoint (ofOver xbar.overObj) where
  K := xbar.K
  field := xbar.field
  structureHom := xbar.structureHom
  hom := 𝟙 (ofOver xbar.overObj)
  isAlgClosed := xbar.isAlgClosed

/-- The identity geometric point has the same source field as the original point. -/
@[simp]
theorem idGeometricPoint_K : (idGeometricPoint xbar).K = xbar.K :=
  rfl

/-- The identity geometric point has the original structure morphism to the base. -/
@[simp]
theorem idGeometricPoint_structureHom :
    (idGeometricPoint xbar).structureHom = xbar.structureHom :=
  rfl

/-- The morphism of the identity geometric point is the identity of its spectrum. -/
@[simp]
theorem idGeometricPoint_hom :
    (idGeometricPoint xbar).hom = 𝟙 (ofOver xbar.overObj) :=
  rfl

/-- Postcomposing the identity geometric point recovers the original morphism. -/
theorem idGeometricPoint_map_hom :
    ((idGeometricPoint xbar).map xbar.hom).hom = xbar.hom :=
  rfl

/-- Postcomposing the identity geometric point recovers the original image point. -/
theorem idGeometricPoint_map_image :
    ((idGeometricPoint xbar).map xbar.hom).image = xbar.image :=
  rfl

/-- The identity presentation object of the small étale site of the source-field spectrum. -/
def idGeometricPoint_sourceObj : smallEtaleSite (ofOver xbar.overObj) :=
  smallEtaleSite.mk (𝟙 (ofOver xbar.overObj))

/-- Global sections on the source-field spectrum, evaluated at its identity chart. -/
def idGeometricPoint_sections :
    Sheaf (smallEtaleTopology (ofOver xbar.overObj)) (Type (u + 1)) ⥤ Type (u + 1) :=
  sheafToPresheaf (smallEtaleTopology (ofOver xbar.overObj)) (Type (u + 1)) ⋙
    (evaluation (smallEtaleSite (ofOver xbar.overObj))ᵒᵖ (Type (u + 1))).obj
      (op (idGeometricPoint_sourceObj xbar))

/-- Geometric inverse image along a geometric point followed by global sections. -/
def pullbackThenSections :
    Sheaf (smallEtaleTopology X) (Type (u + 1)) ⥤ Type (u + 1) :=
  (smallEtaleMorphismOfTopoi xbar.hom).inverseImage ⋙ idGeometricPoint_sections xbar

/-- Pullback followed by sections evaluates the inverse-image sheaf at the identity chart. -/
theorem pullbackThenSections_obj (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    (pullbackThenSections xbar).obj F =
      ((smallEtaleMorphismOfTopoi xbar.hom).inverseImage.obj F).obj.obj
        (op (idGeometricPoint_sourceObj xbar)) :=
  rfl

/-- Transport lifts from the postcomposed identity point to the original geometric point,
preserving their underlying scheme morphisms. -/
def stalkFunctor_imagePoint_fiberHom :
    (toSmallEtalePoint ((idGeometricPoint xbar).map xbar.hom)).fiber ⟶
      (toSmallEtalePoint xbar).fiber := by
  refine
    { app := fun U ↦ TypeCat.ofHom fun
        (α : OverLift ((idGeometricPoint xbar).map xbar.hom) U) ↦
          (OverLift.of α.hom ?_ : OverLift xbar U)
      naturality := ?_ }
  · exact α.fac
  · intros U V f
    rfl

/-- Transport lifts to the postcomposed identity point, preserving their underlying
scheme morphisms. -/
def stalkFunctor_imagePoint_fiberInv :
    (toSmallEtalePoint xbar).fiber ⟶
      (toSmallEtalePoint ((idGeometricPoint xbar).map xbar.hom)).fiber := by
  refine
    { app := fun U ↦ TypeCat.ofHom fun (α : OverLift xbar U) ↦
        (OverLift.of α.hom ?_ : OverLift ((idGeometricPoint xbar).map xbar.hom) U)
      naturality := ?_ }
  · exact α.fac
  · intros U V f
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf fibres at a geometric point and its postcomposed identity point are isomorphic. -/
def stalkFunctor_imagePointIso (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    (toSmallEtalePoint ((idGeometricPoint xbar).map xbar.hom)).sheafFiber.obj F ≅
      (toSmallEtalePoint xbar).sheafFiber.obj F := by
  refine
    { hom := (Hom.sheafFiber ⟨stalkFunctor_imagePoint_fiberHom xbar⟩).app F
      inv := (Hom.sheafFiber ⟨stalkFunctor_imagePoint_fiberInv xbar⟩).app F
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  all_goals
    apply presheafFiber_hom_ext
    intro U α
    simp only [Hom.sheafFiber, Functor.whiskerLeft_app, Hom.presheafFiber_app,
      toPresheafFiber_presheafFiberDesc, toPresheafFiber_presheafFiberDesc_assoc]
    rfl

/-- The identity scheme morphism lifts the identity geometric point through its identity chart. -/
def idGeometricPoint_idLift :
    (toSmallEtalePoint (idGeometricPoint xbar)).fiber.obj (idGeometricPoint_sourceObj xbar) :=
  OverLift.of (𝟙 xbar.overObj) (by
    change (𝟙 (ofOver xbar.overObj) ≫ 𝟙 (ofOver xbar.overObj)) = 𝟙 (ofOver xbar.overObj)
    simp)

/-- A lift of the identity geometric point determines a morphism from the identity chart. -/
def idGeometricPoint_siteHom (U : smallEtaleSite (ofOver xbar.overObj))
    (α : (toSmallEtalePoint (idGeometricPoint xbar)).fiber.obj U) :
    idGeometricPoint_sourceObj xbar ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk α.hom trivial (by
    exact α.fac)

/-- Scheme lifts agree when their underlying morphisms agree. -/
theorem sections_overLift_ext {Y : AlgebraicSpace S} {ybar : GeometricPoint Y}
    {U : smallEtaleSite Y} {α β : OverLift ybar U} (h : α.hom = β.hom) : α = β := by
  cases α
  cases β
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The identity-point sheaf fibre is naturally isomorphic to global sections, by
restriction to the identity chart and the germ map there. -/
def idGeometricPoint_sheafFiber_iso_sections :
    ((toSmallEtalePoint (idGeometricPoint xbar)).sheafFiber :
        Sheaf (smallEtaleTopology (ofOver xbar.overObj)) (Type (u + 1)) ⥤ Type (u + 1)) ≅
      idGeometricPoint_sections xbar := by
  refine NatIso.ofComponents
    (fun G ↦
      { hom :=
          (toSmallEtalePoint (idGeometricPoint xbar)).presheafFiberDesc
            (fun U α ↦ G.obj.map (idGeometricPoint_siteHom xbar U α).op) ?_
        inv :=
          (toSmallEtalePoint (idGeometricPoint xbar)).toPresheafFiber
            (idGeometricPoint_sourceObj xbar) (idGeometricPoint_idLift xbar) G.obj
        hom_inv_id := ?_
        inv_hom_id := ?_ }) ?_
  · intro U V f α
    exact (G.obj.map_comp f.op (idGeometricPoint_siteHom xbar U α).op).symm.trans
      (congrArg G.obj.map (by rfl))
  · apply (toSmallEtalePoint (idGeometricPoint xbar)).presheafFiber_hom_ext
    intro U α
    simp only [toPresheafFiber_presheafFiberDesc_assoc]
    have h : (toSmallEtalePoint (idGeometricPoint xbar)).fiber.map
        (idGeometricPoint_siteHom xbar U α) (idGeometricPoint_idLift xbar) = α := by
      apply sections_overLift_ext
      exact Category.id_comp _
    change G.obj.map (idGeometricPoint_siteHom xbar U α).op ≫
        (toSmallEtalePoint (idGeometricPoint xbar)).toPresheafFiber
          (idGeometricPoint_sourceObj xbar) (idGeometricPoint_idLift xbar) G.obj =
      (toSmallEtalePoint (idGeometricPoint xbar)).toPresheafFiber U α G.obj ≫ 𝟙 _
    simpa only [h, Category.comp_id] using
      (toSmallEtalePoint (idGeometricPoint xbar)).toPresheafFiber_w
        (idGeometricPoint_siteHom xbar U α) (idGeometricPoint_idLift xbar) G.obj
  · simp only [toPresheafFiber_presheafFiberDesc]
    change G.obj.map (idGeometricPoint_siteHom xbar _ (idGeometricPoint_idLift xbar)).op = 𝟙 _
    have h : idGeometricPoint_siteHom xbar _ (idGeometricPoint_idLift xbar) = 𝟙 _ := rfl
    simpa only [h, op_id] using G.obj.map_id _
  · intro G H f
    apply (toSmallEtalePoint (idGeometricPoint xbar)).presheafFiber_hom_ext
    intro U α
    change (toSmallEtalePoint (idGeometricPoint xbar)).toPresheafFiber U α G.obj ≫
        ((toSmallEtalePoint (idGeometricPoint xbar)).presheafFiber.map f.hom ≫ _) = _
    simp only [toPresheafFiber_naturality_assoc, toPresheafFiber_presheafFiberDesc,
      toPresheafFiber_presheafFiberDesc_assoc]
    exact (f.hom.naturality (idGeometricPoint_siteHom xbar U α).op).symm

/-- The identity object of the spaces étale site of the source-field spectrum. -/
def idGeometricPoint_spacesSelf : spacesEtaleSite (ofOver xbar.overObj) :=
  spacesEtaleSite.self (ofOver xbar.overObj)

/-- The identity morphism lifts the identity geometric point through the spaces-site identity. -/
def idGeometricPoint_spacesIdLift :
    (toSpacesEtalePoint (idGeometricPoint xbar)).fiber.obj
      (idGeometricPoint_spacesSelf xbar) :=
  Over.homMk (𝟙 (ofOver xbar.overObj)) (Category.id_comp _)

/-- A lift of the identity geometric point determines a spaces-site morphism from the identity. -/
def idGeometricPoint_spacesSiteHom (V : spacesEtaleSite (ofOver xbar.overObj))
    (β : (toSpacesEtalePoint (idGeometricPoint xbar)).fiber.obj V) :
    idGeometricPoint_spacesSelf xbar ⟶ V :=
  MorphismProperty.Over.homMk β.left (by exact β.w)

set_option backward.isDefEq.respectTransparency false in
/-- On the spaces étale site, the identity-point fibre is evaluation at the identity object. -/
def idGeometricPoint_spacesSheafFiber_iso_sections :
    ((toSpacesEtalePoint (idGeometricPoint xbar)).sheafFiber :
        Sheaf (spacesEtaleTopology (ofOver xbar.overObj)) (Type (u + 1)) ⥤ Type (u + 1)) ≅
      sheafToPresheaf (spacesEtaleTopology (ofOver xbar.overObj)) (Type (u + 1)) ⋙
        (evaluation (spacesEtaleSite (ofOver xbar.overObj))ᵒᵖ (Type (u + 1))).obj
          (op (idGeometricPoint_spacesSelf xbar)) := by
  refine NatIso.ofComponents
    (fun G ↦
      { hom :=
          (toSpacesEtalePoint (idGeometricPoint xbar)).presheafFiberDesc
            (fun V β ↦ G.obj.map (idGeometricPoint_spacesSiteHom xbar V β).op) ?_
        inv :=
          (toSpacesEtalePoint (idGeometricPoint xbar)).toPresheafFiber
            (idGeometricPoint_spacesSelf xbar) (idGeometricPoint_spacesIdLift xbar) G.obj
        hom_inv_id := ?_
        inv_hom_id := ?_ }) ?_
  · intro U V f β
    refine (G.obj.map_comp f.op (idGeometricPoint_spacesSiteHom xbar U β).op).symm.trans ?_
    apply congrArg G.obj.map
    apply congrArg Quiver.Hom.op
    apply MorphismProperty.Over.Hom.ext
    rfl
  · apply (toSpacesEtalePoint (idGeometricPoint xbar)).presheafFiber_hom_ext
    intro V β
    simp only [toPresheafFiber_presheafFiberDesc_assoc]
    have h : (toSpacesEtalePoint (idGeometricPoint xbar)).fiber.map
        (idGeometricPoint_spacesSiteHom xbar V β) (idGeometricPoint_spacesIdLift xbar) = β := by
      apply Over.OverMorphism.ext
      exact Category.id_comp _
    change G.obj.map (idGeometricPoint_spacesSiteHom xbar V β).op ≫
        (toSpacesEtalePoint (idGeometricPoint xbar)).toPresheafFiber
          (idGeometricPoint_spacesSelf xbar) (idGeometricPoint_spacesIdLift xbar) G.obj =
      (toSpacesEtalePoint (idGeometricPoint xbar)).toPresheafFiber V β G.obj ≫ 𝟙 _
    simpa only [h, Category.comp_id] using
      (toSpacesEtalePoint (idGeometricPoint xbar)).toPresheafFiber_w
        (idGeometricPoint_spacesSiteHom xbar V β) (idGeometricPoint_spacesIdLift xbar) G.obj
  · simp only [toPresheafFiber_presheafFiberDesc]
    change G.obj.map (idGeometricPoint_spacesSiteHom xbar _ (idGeometricPoint_spacesIdLift xbar)).op = 𝟙 _
    have h : idGeometricPoint_spacesSiteHom xbar _ (idGeometricPoint_spacesIdLift xbar) = 𝟙 _ := rfl
    simpa only [h, op_id] using G.obj.map_id _
  · intro G H f
    apply (toSpacesEtalePoint (idGeometricPoint xbar)).presheafFiber_hom_ext
    intro V β
    change (toSpacesEtalePoint (idGeometricPoint xbar)).toPresheafFiber V β G.obj ≫
        ((toSpacesEtalePoint (idGeometricPoint xbar)).presheafFiber.map f.hom ≫ _) = _
    simp only [toPresheafFiber_naturality_assoc, toPresheafFiber_presheafFiberDesc,
      toPresheafFiber_presheafFiberDesc_assoc]
    exact (f.hom.naturality (idGeometricPoint_spacesSiteHom xbar V β).op).symm

/-- The presentation inclusion sends the identity chart to the spaces-site identity object. -/
def idGeometricPoint_inclusionSelfIso :
    (smallEtaleToSpaces (ofOver xbar.overObj)).obj (idGeometricPoint_sourceObj xbar) ≅
      idGeometricPoint_spacesSelf xbar :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by rfl)

/-- Evaluation at the spaces-site identity agrees with evaluation at the included identity chart. -/
def idGeometricPoint_evalInclusionIso
    (G : Sheaf (spacesEtaleTopology (ofOver xbar.overObj)) (Type (u + 1))) :
    G.obj.obj (op (idGeometricPoint_spacesSelf xbar)) ≅
      G.obj.obj
        (op ((smallEtaleToSpaces (ofOver xbar.overObj)).obj
          (idGeometricPoint_sourceObj xbar))) :=
  G.obj.mapIso (idGeometricPoint_inclusionSelfIso xbar).op

/-- Étale base change to the source-field spectrum is a morphism of sites. -/
instance etaleBaseChange_hom_isMorphismOfSites :
    IsMorphismOfSites (smallEtaleTopology X)
      (spacesEtaleTopology (ofOver xbar.overObj)) (etaleBaseChange xbar.hom) :=
  { toIsContinuous := inferInstance
    preservesFiniteLimits_sheafPullback := inferInstance }

set_option backward.isDefEq.respectTransparency false in
/-- A scheme lift of the image point induces the universal lift through its étale base change. -/
def smallLift_to_baseChangeLift (U : smallEtaleSite X)
    (α : (toSmallEtalePoint ((idGeometricPoint xbar).map xbar.hom)).fiber.obj U) :
    (etaleLiftFunctor (idGeometricPoint xbar)).obj ((etaleBaseChange xbar.hom).obj U) := by
  refine Over.homMk
    (pullback.lift (𝟙 (yoneda.obj xbar.overObj)) (ofOverMap α.hom) ?_ :
      ofOver xbar.overObj ⟶ etaleBaseChangeSpace xbar.hom U) ?_
  · exact α.fac.symm
  · exact pullback.lift_fst (f := homFunctor xbar.hom) (g := homFunctor U.hom) _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Projection from the étale base change recovers a scheme lift of the image point. -/
def baseChangeLift_to_smallLift (U : smallEtaleSite X)
    (β : (etaleLiftFunctor (idGeometricPoint xbar)).obj ((etaleBaseChange xbar.hom).obj U)) :
    (toSmallEtalePoint ((idGeometricPoint xbar).map xbar.hom)).fiber.obj U :=
  OverLift.of
    (Yoneda.fullyFaithful.preimage (β.left ≫ etaleBaseChangeSnd xbar.hom U)) (by
      change yoneda.map (Yoneda.fullyFaithful.preimage
        (β.left ≫ etaleBaseChangeSnd xbar.hom U)) ≫ U.hom = xbar.hom
      calc
        _ = (β.left ≫ etaleBaseChangeSnd xbar.hom U) ≫ U.hom :=
          congrArg (fun k ↦ k ≫ U.hom) (Yoneda.fullyFaithful.map_preimage _)
        _ = β.left ≫ (etaleBaseChangeSnd xbar.hom U ≫ U.hom) := Category.assoc _ _ _
        _ = β.left ≫ (etaleBaseChangeHom xbar.hom U ≫ xbar.hom) :=
          congrArg (fun k ↦ β.left ≫ k) (etaleBaseChange_isPullback xbar.hom U).w.symm
        _ = (β.left ≫ etaleBaseChangeHom xbar.hom U) ≫ xbar.hom :=
          (Category.assoc _ _ _).symm
        _ = (𝟙 (ofOver xbar.overObj)) ≫ xbar.hom :=
          congrArg (fun k ↦ k ≫ xbar.hom) β.w
        _ = xbar.hom := Category.id_comp _)

/-- The stalk at a geometric point identifies with sections of geometric inverse image
through image-point transport and the inverse-image stalk comparison. -/
def stalkFunctorIsoPullback_component (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    (toSmallEtalePoint xbar).sheafFiber.obj F ≅ (pullbackThenSections xbar).obj F :=
  (stalkFunctor_imagePointIso xbar F).symm ≪≫
    (smallEtaleInverseImage_stalkIso xbar.hom (idGeometricPoint xbar) F).symm ≪≫
    (idGeometricPoint_sheafFiber_iso_sections xbar).app
      ((smallEtaleMorphismOfTopoi xbar.hom).inverseImage.obj F)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a spaces-site sheaf commutes with the stalk comparison. -/
theorem sections_restrictionStalkIso_naturality
    {S : Scheme.{u}} {Y : AlgebraicSpace S} (ybar : GeometricPoint Y)
    {F G : Sheaf (spacesEtaleTopology Y) (Type (u + 1))} (a : F ⟶ G) :
    ((smallEtalePresentationRestriction Y) ⋙ (toSmallEtalePoint ybar).sheafFiber).map a ≫
        (smallEtaleRestrictionStalkIso ybar G).hom =
      (smallEtaleRestrictionStalkIso ybar F).hom ≫ (toSpacesEtalePoint ybar).sheafFiber.map a := by
  apply (toSmallEtalePoint ybar).presheafFiber_hom_ext
  intro U α
  change (toSmallEtalePoint ybar).toPresheafFiber U α
      ((smallEtalePresentationRestriction Y).obj F).obj ≫
      ((toSmallEtalePoint ybar).presheafFiber.map
        ((smallEtalePresentationRestriction Y).map a).hom ≫ _) = _
  calc
    _ = ((smallEtalePresentationRestriction Y).map a).hom.app (op U) ≫
        ((toSmallEtalePoint ybar).toPresheafFiber U α
          ((smallEtalePresentationRestriction Y).obj G).obj ≫
          (smallEtaleRestrictionStalkIso ybar G).hom) :=
      (toSmallEtalePoint ybar).toPresheafFiber_naturality_assoc _ _ _ _
    _ = a.hom.app (op ((smallEtaleToSpaces Y).obj U)) ≫
        (toSpacesEtalePoint ybar).toPresheafFiber ((smallEtaleToSpaces Y).obj U)
          (Over.homMk (ofOverMap α.hom) α.fac) G.obj :=
      congrArg (fun k ↦ a.hom.app (op ((smallEtaleToSpaces Y).obj U)) ≫ k)
        (smallEtaleRestrictionStalkIso_toPresheafFiber ybar G U α)
    _ = (toSpacesEtalePoint ybar).toPresheafFiber ((smallEtaleToSpaces Y).obj U)
          (Over.homMk (ofOverMap α.hom) α.fac) F.obj ≫
        (toSpacesEtalePoint ybar).sheafFiber.map a :=
      ((toSpacesEtalePoint ybar).toPresheafFiber_naturality a.hom _ _).symm
    _ = ((toSmallEtalePoint ybar).toPresheafFiber U α
        ((smallEtalePresentationRestriction Y).obj F).obj ≫
          (smallEtaleRestrictionStalkIso ybar F).hom) ≫
        (toSpacesEtalePoint ybar).sheafFiber.map a :=
      congrArg (fun k ↦ k ≫ (toSpacesEtalePoint ybar).sheafFiber.map a)
        (smallEtaleRestrictionStalkIso_toPresheafFiber ybar F U α).symm
    _ = _ := Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image stalk comparison is natural in the original sheaf. -/
theorem sections_inverseImageStalkIso_naturality
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) (xbar : GeometricPoint X)
    {F G : Sheaf (smallEtaleTopology Y) (Type (u + 1))} (a : F ⟶ G) :
    ((smallEtaleMorphismOfTopoi f).inverseImage ⋙ (toSmallEtalePoint xbar).sheafFiber).map a ≫
        (smallEtaleInverseImage_stalkIso f xbar G).hom =
      (smallEtaleInverseImage_stalkIso f xbar F).hom ≫
        (toSmallEtalePoint (xbar.map f)).sheafFiber.map a := by
  let r (Z : AlgebraicSpace S) (zbar : GeometricPoint Z) :
      smallEtalePresentationRestriction Z ⋙ (toSmallEtalePoint zbar).sheafFiber ≅
        (toSpacesEtalePoint zbar).sheafFiber :=
    NatIso.ofComponents (smallEtaleRestrictionStalkIso zbar)
      (fun a ↦ sections_restrictionStalkIso_naturality zbar a)
  let c := NatIso.ofComponents (smallEtaleInverseImage_comapStalkIso f xbar)
    (fun a ↦ (Hom.sheafFiber ⟨smallEtaleInverseImage_comapFiberHom f xbar⟩).naturality a)
  let b := ((toSpacesEtalePoint xbar).sheafFiberComapIsoOfMorphismOfSites
    (h_small := initiallySmall_of_essentiallySmall _)
    (spacesEtalePullback f) (Type (u + 1))).symm ≪≫ c
  let e : (smallEtaleMorphismOfTopoi f).inverseImage ⋙
        (toSmallEtalePoint xbar).sheafFiber ≅
      (toSmallEtalePoint (xbar.map f)).sheafFiber :=
    Functor.isoWhiskerLeft (smallEtaleInclusionDirectImage Y ⋙
        (spacesEtaleMorphismOfTopoi f).inverseImage) (r X xbar) ≪≫
      Functor.isoWhiskerLeft (smallEtaleInclusionDirectImage Y) b ≪≫
      (Functor.isoWhiskerLeft (smallEtaleInclusionDirectImage Y) (r Y (xbar.map f))).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePresentationCounitIso Y)
        (toSmallEtalePoint (xbar.map f)).sheafFiber
  exact e.hom.naturality a


set_option backward.isDefEq.respectTransparency false in
/-- The small étale stalk functor at a geometric point is naturally isomorphic to geometric
inverse image along that point followed by global sections on its source-field spectrum. -/
def stalkFunctorIsoPullback :
    ((toSmallEtalePoint xbar).sheafFiber :
        Sheaf (smallEtaleTopology X) (Type (u + 1)) ⥤ Type (u + 1)) ≅
      pullbackThenSections xbar :=
  NatIso.ofComponents (fun F ↦ stalkFunctorIsoPullback_component xbar F)
    (by
      intro F G a
      let i := NatIso.ofComponents (stalkFunctor_imagePointIso xbar)
        (fun a ↦ (Hom.sheafFiber ⟨stalkFunctor_imagePoint_fiberHom xbar⟩).naturality a)
      let j : (smallEtaleMorphismOfTopoi xbar.hom).inverseImage ⋙
          (toSmallEtalePoint (idGeometricPoint xbar)).sheafFiber ≅
            (toSmallEtalePoint ((idGeometricPoint xbar).map xbar.hom)).sheafFiber :=
        NatIso.ofComponents (smallEtaleInverseImage_stalkIso xbar.hom (idGeometricPoint xbar))
        (fun a ↦ sections_inverseImageStalkIso_naturality xbar.hom (idGeometricPoint xbar) a)
      let e := i.symm ≪≫ j.symm ≪≫ Functor.isoWhiskerLeft
        (smallEtaleMorphismOfTopoi xbar.hom).inverseImage (idGeometricPoint_sheafFiber_iso_sections xbar)
      exact e.hom.naturality a)

/-- The components of the stalk-to-pullback natural isomorphism are the canonical comparisons. -/
theorem stalkFunctorIsoPullback_app (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    (stalkFunctorIsoPullback xbar).app F = stalkFunctorIsoPullback_component xbar F :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint
