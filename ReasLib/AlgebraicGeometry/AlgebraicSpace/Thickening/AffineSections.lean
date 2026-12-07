module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite.AffineDescent

/-!
# Surjectivity of structure maps of thickenings on affine spaces-étale objects

The canonical structure map of a thickening is surjective on sections over
every affine object of the spaces-étale site.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening

/- The geometric input needed here is the affine étale lift supplied by
`spacesEtaleThickeningLift`.  Its affineness follows from the explicitly
constructed closed-fibre thickening `immersion`; the remaining comparison
identifies the concrete inverse-image component with the affine quotient map. -/
theorem affine_lift_isAffine
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    (U : spacesEtaleSite X) [IsAffine U.left] :
    IsAffine ((spacesEtaleThickeningLift i).obj U).left := by
  rw [spacesEtaleThickeningLift_obj_left]
  letI : IsThickening (ThickeningConstruction.immersion i U) :=
    ThickeningConstruction.immersion_isThickening i U
  exact IsAffine.of_isFinite_surjective (ThickeningConstruction.immersion i U)

/-- The unit of the actual geometric adjunction, restricted along a specified
arrow into the pullback object. This constructs a section of the inverse-image
ring sheaf without selecting a preimage of the structure map. -/
def sectionUnit {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (W : spacesEtaleSite Y) (U : spacesEtaleSite X)
    (a : U ⟶ (spacesEtalePullback f).obj W)
    (r : (spacesStructureSheaf Y).obj.obj (op W)) :
    (closedStructureSheaf f).obj.obj (op U) :=
  let F := (spacesRingedToposHom f).toTopos
  let Q := (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj
    (spacesStructureSheaf Y)
  ((F.ringInverseImageForgetIso.inv.app (spacesStructureSheaf Y)).hom.app (op U))
    ((F.inverseImage.obj Q).obj.map a.op
      ((F.adjunction.unit.app Q).hom.app (op W) r))

set_option backward.isDefEq.respectTransparency false in
private theorem spacesRingedToposHom_underlyingMap_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (spacesRingedToposHom f).underlyingMap =
      (((spacesRingedToposHom f).toTopos.adjunction.homEquiv _ _).symm
        ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
          (spacesStructureSheafMap f))) := by
  ext U x
  simp [RingedSite.ToposHom.underlyingMap, spacesRingedToposHom,
    RingedSite.ToposHom.ofDirectImage, RingedSite.ToposHom.Direct.inverseStructureMap,
    RingedSite.ToposHom.Direct.inverseMap, MorphismOfTopoiIn.ringInverseImageForgetIso,
    MorphismOfTopoiIn.internalRingInverseImageForgetIso,
    Functor.mapRingOfFiniteProductsForgetIso,
    Sheaf.InternalRing.toInternalForgetIso, Sheaf.InternalRing.fromInternalForgetIso,
    Sheaf.InternalRing.toFromIso,
    MorphismOfTopoiIn.internalRingAdjunction, Functor.mapRingOfFiniteProductsAdjunction,
    Functor.mapRingAdjunction]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ringEvaluation_atlas {S : Scheme.{u}} (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u}) (W : spacesEtaleSite X)
    (a : StructuredArrow (op W) (SpacesEtale.AtlasCharts.inclusion X).op) :
    EtaleRingedTopos.ringExtensionEvaluation X Q a.hom.unop =
      ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
        ((EtaleRingedTopos.ringSmallEquivalence X).functor.obj Q).obj (op W)).hom ≫
          limit.π _ a := by
  letI := EtaleRingedTopos.ringChartLimits X
  rw [Functor.ranObjObjIsoLimit_hom_π]
  dsimp only [EtaleRingedTopos.ringExtensionEvaluation]
  congr 1
  let N := ((smallEtaleToSpaces X).sheafPushforwardContinuous RingCat.{u}
    (smallEtaleTopology X) (spacesEtaleTopology X)).obj
      ((EtaleRingedTopos.ringExtension X).obj Q)
  let t : (SmallEtale.AtlasCharts.inclusion X).op ⋙ N.obj ⟶
      (SmallEtale.AtlasCharts.inclusion X).op ⋙ Q.obj :=
    ((EtaleRingedTopos.ringSpaceEquivalence X).counitIso.hom.app
      ((EtaleRingedTopos.ringSmallEquivalence X).functor.obj Q)).hom
  have h := congrArg (fun t ↦ t.app a.right)
    (Functor.IsCoverDense.sheafHom_restrict_eq (G := SmallEtale.AtlasCharts.inclusion X)
      (ℱ := N.obj) (ℱ' := Q) t)
  change _ = (((EtaleRingedTopos.ringSpaceEquivalence X).toAdjunction.counit.app
    ((EtaleRingedTopos.ringSmallEquivalence X).functor.obj Q)).hom.app a.right) at h
  change _ = ((((SpacesEtale.AtlasCharts.inclusion X).sheafAdjunctionCocontinuous
    RingCat.{u} (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)).counit.app
      ((EtaleRingedTopos.ringSmallEquivalence X).functor.obj Q)).hom.app a.right) at h
  rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom,
    Functor.ranAdjunction_counit] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Applying the actual inverse-image structure map to `sectionUnit` recovers
the direct-image structure map restricted along the supplied arrow. -/
theorem sectionUnit_structureMap {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (W : spacesEtaleSite Y) (U : spacesEtaleSite X)
    (a : U ⟶ (spacesEtalePullback f).obj W)
    (r : (spacesStructureSheaf Y).obj.obj (op W)) :
    (closedStructureSheaf_structureMap f).hom.app (op U) (sectionUnit f W U a r) =
      (spacesStructureSheaf X).obj.map a.op ((spacesStructureSheafMap f).hom.app (op W) r) := by
  let F := (spacesRingedToposHom f).toTopos
  let Q := (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj
    (spacesStructureSheaf Y)
  have hu : F.adjunction.unit.app Q ≫ F.pushforward.map
      (spacesRingedToposHom f).underlyingMap =
      (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
        (spacesStructureSheafMap f) := by
    rw [spacesRingedToposHom_underlyingMap_eq]
    exact (F.adjunction.homEquiv _ _).apply_symm_apply _
  have hn := ConcreteCategory.congr_hom
    ((spacesRingedToposHom f).underlyingMap.hom.naturality a.op)
    ((F.adjunction.unit.app Q).hom.app (op W) r)
  have hur := congrArg (fun k ↦ k.hom.app (op W) r) hu
  exact hn.trans (congrArg ((spacesStructureSheaf X).obj.map a.op) hur)

set_option backward.isDefEq.respectTransparency false in
private theorem ringEvaluation_restrict {S : Scheme.{u}} (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u})
    {W : spacesEtaleSite X} {A B : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj A ⟶ W) (h : B ⟶ A) :
    EtaleRingedTopos.ringExtensionEvaluation X Q ((smallEtaleToSpaces X).map h ≫ a) =
      EtaleRingedTopos.ringExtensionEvaluation X Q a ≫ Q.obj.map h.op := by
  dsimp only [EtaleRingedTopos.ringExtensionEvaluation]
  rw [op_comp, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun t ↦ ((EtaleRingedTopos.ringExtension X).obj Q).obj.map a.op ≫ t)
    (((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app Q).hom.naturality h.op)

set_option backward.isDefEq.respectTransparency false in
private theorem ringStructureMap_chart {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (A : smallEtaleSite X) (B : smallEtaleSite Y)
    (k : (smallEtaleToSpaces X).obj A ⟶ (etaleBaseChange f).obj B)
    (g : A.left ⟶ B.left) (hg : k.left ≫ etaleBaseChangeSnd f B = ofOverMap g)
    (r : (structureSheaf Y).obj.obj (op B)) :
    EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) k
        ((EtaleRingedTopos.ringExtensionStructureMap f).hom.app (op B) r) =
      g.left.appTop r := by
  letI := EtaleRingedTopos.ringChartLimits X
  apply Functor.IsCoverDense.ext (SmallEtale.AtlasCharts.inclusion X)
    (EtaleRingedTopos.structureTypes X) A
  intro V h
  let d : StructuredArrow (op ((etaleBaseChange f).obj B))
      (SpacesEtale.AtlasCharts.inclusion X).op :=
    StructuredArrow.mk ((smallEtaleToSpaces X).map h ≫ k).op
  have hn := ConcreteCategory.congr_hom
    (ringEvaluation_restrict X (structureSheaf X) k h)
      ((EtaleRingedTopos.ringExtensionStructureMap f).hom.app (op B) r)
  have hf : (EtaleRingedTopos.ringExtensionStructureMap f).hom.app (op B) ≫
      EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) d.hom.unop =
        (EtaleRingedTopos.ringStructureCone f B).π.app d := by
    rw [ringEvaluation_atlas]
    change (limit.lift _ (EtaleRingedTopos.ringStructureCone f B) ≫ _ ) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, limit.lift_π]
  have hs : EtaleRingedTopos.schemeMap f B d = h.left ≫ g := by
    change yonedaEquiv ((ofOverMap h.left ≫ k.left) ≫ etaleBaseChangeSnd f B) = _
    erw [Category.assoc, hg]
    change yonedaEquiv (yoneda.map h.left ≫ yoneda.map g) = _
    rw [← Functor.map_comp, yonedaEquiv_yoneda_map]
  exact hn.symm.trans ((ConcreteCategory.congr_hom hf r).trans
    (congrArg (fun t ↦ t.left.appTop r) hs))

set_option backward.isDefEq.respectTransparency false in
private theorem directStructureMap_chart {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (W : spacesEtaleSite Y) (U : spacesEtaleSite X)
    (a : U ⟶ (spacesEtalePullback f).obj W)
    (A : smallEtaleSite X) (B : smallEtaleSite Y)
    (α : (smallEtaleToSpaces X).obj A ⟶ U)
    (β : (smallEtaleToSpaces Y).obj B ⟶ W) (g : A.left ⟶ B.left)
    (hg : ofOverMap g ≫ β.left =
      α.left ≫ a.left ≫ pullback.fst W.hom f)
    (r : (spacesStructureSheaf Y).obj.obj (op W)) :
    EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) α
        ((spacesStructureSheaf X).obj.map a.op ((spacesStructureSheafMap f).hom.app (op W) r)) =
      g.left.appTop
        (EtaleRingedTopos.ringExtensionEvaluation Y (structureSheaf Y) β r) := by
  have hβ : β.left ≫ W.hom = B.hom := β.w
  have hα : α.left ≫ U.hom = A.hom := α.w
  have ha : a.left ≫ pullback.snd W.hom f = U.hom := a.w
  have hs : ofOverMap g ≫ B.hom = A.hom ≫ f := by
    calc
      ofOverMap g ≫ B.hom = (ofOverMap g ≫ β.left) ≫ W.hom := by
        rw [Category.assoc, hβ]
      _ = (α.left ≫ a.left ≫ pullback.fst W.hom f) ≫ W.hom := by rw [hg]
      _ = (α.left ≫ a.left ≫ pullback.snd W.hom f) ≫ f := by
        simp only [Category.assoc, pullback.condition]
      _ = A.hom ≫ f := by
        rw [ha, hα]
  let c : (smallEtaleToSpaces X).obj A ⟶
      (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj B) :=
    MorphismProperty.Over.homMk (pullback.lift (ofOverMap g) A.hom hs)
      (pullback.lift_snd _ _ _)
  have hc : c ≫ (spacesEtalePullback f).map β = α ≫ a := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · change (c.left ≫ ((spacesEtalePullback f).map β).left) ≫ pullback.fst W.hom f =
        (α.left ≫ a.left) ≫ pullback.fst W.hom f
      simp only [Category.assoc, spacesEtalePullback, MorphismProperty.Over.pullback_map_left,
        pullback.lift_fst]
      change (pullback.lift (ofOverMap g) A.hom hs ≫ pullback.fst B.hom f) ≫ β.left = _
      rw [pullback.lift_fst]
      exact hg
    · change (c.left ≫ ((spacesEtalePullback f).map β).left) ≫ pullback.snd W.hom f =
        (α.left ≫ a.left) ≫ pullback.snd W.hom f
      simp only [Category.assoc, spacesEtalePullback, MorphismProperty.Over.pullback_map_left,
        pullback.lift_snd]
      change pullback.lift (ofOverMap g) A.hom hs ≫ pullback.snd B.hom f =
        α.left ≫ a.left ≫ pullback.snd W.hom f
      rw [pullback.lift_snd, ha]
      exact α.w.symm
  let e := (smallEtaleInclusion_comp_spacesEtalePullback f).hom.app B
  let k := c ≫ e
  have he : spacesEtalePullbackInclusionSpaceIsoHom f B ≫ etaleBaseChangeSnd f B =
      pullback.fst B.hom f := by
    exact pullback.lift_snd (C := (Over S)ᵒᵖ ⥤ Type u) _ _ _
  have hk : k.left ≫ etaleBaseChangeSnd f B = ofOverMap g := by
    calc
      k.left ≫ etaleBaseChangeSnd f B = c.left ≫
          (spacesEtalePullbackInclusionSpaceIsoHom f B ≫ etaleBaseChangeSnd f B) :=
        Category.assoc _ _ _
      _ = c.left ≫ pullback.fst B.hom f := congrArg (fun h ↦ c.left ≫ h) he
      _ = ofOverMap g := pullback.lift_fst _ _ _
  have hn := ConcreteCategory.congr_hom ((spacesStructureSheafMap f).hom.naturality β.op) r
  change (spacesStructureSheafMap f).hom.app (op ((smallEtaleToSpaces Y).obj B))
      ((spacesStructureSheaf Y).obj.map β.op r) =
    (spacesStructureSheaf X).obj.map ((spacesEtalePullback f).map β).op
      ((spacesStructureSheafMap f).hom.app (op W) r) at hn
  have hspec := congrArg (fun t ↦ t.hom.app (op B) ((spacesStructureSheaf Y).obj.map β.op r))
    (spacesStructureSheafMapSmall_spec f)
  calc
    _ = EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) (α ≫ a)
        ((spacesStructureSheafMap f).hom.app (op W) r) := by
      simp [EtaleRingedTopos.ringExtensionEvaluation, Functor.map_comp]
      rfl
    _ = EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X)
        (c ≫ (spacesEtalePullback f).map β)
        ((spacesStructureSheafMap f).hom.app (op W) r) := by rw [hc]
    _ = EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) c
        ((spacesStructureSheafMap f).hom.app (op ((smallEtaleToSpaces Y).obj B))
          ((spacesStructureSheaf Y).obj.map β.op r)) := by
      dsimp only [EtaleRingedTopos.ringExtensionEvaluation]
      simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      exact congrArg (fun x ↦
        EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) c x) hn.symm
    _ = EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) c
        ((spacesStructureSheafMapSmall f).hom.app (op B)
          (EtaleRingedTopos.ringExtensionEvaluation Y (structureSheaf Y) β r)) := by
      exact congrArg (EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) c) hspec.symm
    _ = EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) k
        ((EtaleRingedTopos.ringExtensionStructureMap f).hom.app (op B)
          (EtaleRingedTopos.ringExtensionEvaluation Y (structureSheaf Y) β r)) := by
      simp [EtaleRingedTopos.ringExtensionEvaluation, spacesStructureSheafMapSmall,
        Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp,
        Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans,
        k, e, Functor.map_comp]
      rfl
    _ = _ := ringStructureMap_chart f A B k g hk _

set_option backward.isDefEq.respectTransparency false in
/-- On scheme charts, the inverse-image structure map applied to the geometric
unit is pullback of regular functions along the specified scheme morphism.
No affineness or thickening assumption is needed for this comparison. -/
theorem sectionUnit_chart {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (W : spacesEtaleSite Y) (U : spacesEtaleSite X)
    (a : U ⟶ (spacesEtalePullback f).obj W)
    (A : smallEtaleSite X) (B : smallEtaleSite Y)
    (α : (smallEtaleToSpaces X).obj A ⟶ U)
    (β : (smallEtaleToSpaces Y).obj B ⟶ W) (g : A.left ⟶ B.left)
    (hg : ofOverMap g ≫ β.left =
      α.left ≫ a.left ≫ pullback.fst W.hom f)
    (r : (spacesStructureSheaf Y).obj.obj (op W)) :
    EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) α
        ((closedStructureSheaf_structureMap f).hom.app (op U)
          (sectionUnit f W U a r)) =
      g.left.appTop
        (EtaleRingedTopos.ringExtensionEvaluation Y (structureSheaf Y) β r) := by
  rw [sectionUnit_structureMap]
  exact directStructureMap_chart f W U a A B α β g hg r

set_option backward.isDefEq.respectTransparency false in
/-- The closed immersion into the specified affine lift is surjective on
functions. Scheme representatives are eliminated only in this proposition;
the section in the actual inverse-image sheaf is given by `sectionUnit`. -/
theorem structureMap_app_surjective_via_affineLift
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    (U : spacesEtaleSite X) [IsAffine U.left] :
    Function.Surjective ((closedStructureSheaf_structureMap i).hom.app (op U)).hom := by
  let W := (spacesEtaleThickeningLift i).obj U
  letI : IsAffine W.left := affine_lift_isAffine i U
  obtain ⟨A₀, hA, ⟨eA⟩⟩ := IsAffine.spec U.left
  obtain ⟨B₀, hB, ⟨eB⟩⟩ := IsAffine.spec W.left
  letI := hA
  letI := hB
  let A : smallEtaleSite X := smallEtaleSite.mk (eA.inv ≫ U.hom) (by
    exact @Etale.etale_comp _ _ _ eA.inv _ U.hom (Etale.of_isIso _) U.prop)
  let B : smallEtaleSite X' := smallEtaleSite.mk (eB.inv ≫ W.hom) (by
    exact @Etale.etale_comp _ _ _ eB.inv _ W.hom (Etale.of_isIso _) W.prop)
  let α : (smallEtaleToSpaces X).obj A ≅ U :=
    MorphismProperty.Over.isoMk eA.symm (by rfl)
  let β : (smallEtaleToSpaces X').obj B ≅ W :=
    MorphismProperty.Over.isoMk eB.symm (by rfl)
  let j := ThickeningConstruction.immersion i U
  let g : A₀ ⟶ B₀ := ofOverPreimage (eA.inv ≫ j ≫ eB.hom)
  have hg : ofOverMap g = eA.inv ≫ j ≫ eB.hom :=
    Yoneda.fullyFaithful.map_preimage _
  let eA' : U.left.functorOfPoints ≅ yoneda.obj A₀ :=
    { hom := eA.hom, inv := eA.inv,
      hom_inv_id := eA.hom_inv_id, inv_hom_id := eA.inv_hom_id }
  let eB' : W.left.functorOfPoints ≅ yoneda.obj B₀ :=
    { hom := eB.hom, inv := eB.inv,
      hom_inv_id := eB.hom_inv_id, inv_hom_id := eB.inv_hom_id }
  letI : IsThickening j := ThickeningConstruction.immersion_isThickening i U
  have hp : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u)
      eA.inv (yoneda.map g) j eB.inv := by
    letI : IsIso eA'.inv := eA'.isIso_inv
    letI : IsIso eB'.inv := eB'.isIso_inv
    change IsPullback eA'.inv (yoneda.map g) j eB'.inv
    apply IsPullback.of_horiz_isIso
    constructor
    change eA'.inv ≫ (j : U.left.functorOfPoints ⟶ W.left.functorOfPoints) =
      yoneda.map g ≫ eB'.inv
    have hg' : yoneda.map g = eA'.inv ≫
        (j : U.left.functorOfPoints ⟶ W.left.functorOfPoints) ≫ eB'.hom := hg
    rw [hg']
    simp only [Category.assoc, eB'.hom_inv_id]
    exact congrArg (fun k : U.left.functorOfPoints ⟶ W.left.functorOfPoints ↦ eA'.inv ≫ k)
      (Category.comp_id (j : U.left.functorOfPoints ⟶ W.left.functorOfPoints)).symm
  letI : AlgebraicGeometry.IsClosedImmersion g.left :=
    ((AlgebraicSpace.IsClosedImmersion.spec j).mp inferInstance).2 eB.inv eA.inv g hp
  have hsurj : Function.Surjective g.left.appTop :=
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine g.left).2
  let a : U ⟶ (spacesEtalePullback i).obj W :=
    (spacesEtaleThickeningLift_reduction i).hom.app U
  have hw : ofOverMap g ≫ β.hom.left =
      α.hom.left ≫ a.left ≫ pullback.fst W.hom i := by
    change ofOverMap g ≫ eB.inv =
      eA.inv ≫ ThickeningConstruction.toClosedFiber i U ≫
        pullback.fst (ThickeningConstruction.hom i U) i
    rw [hg]
    have hcancel : (eA.inv ≫ j ≫ eB.hom) ≫ eB.inv = eA.inv ≫ j := by
      simp only [Category.assoc, eB.hom_inv_id]
      exact congrArg (fun k : U.left ⟶ W.left ↦ eA.inv ≫ k)
        (Category.comp_id (j : U.left ⟶ W.left))
    rw [hcancel, ThickeningConstruction.toClosedFiber, pullback.lift_fst]
  let p := EtaleRingedTopos.ringExtensionEvaluation X (structureSheaf X) α.hom
  let q := EtaleRingedTopos.ringExtensionEvaluation X' (structureSheaf X') β.hom
  have hp_iso : IsIso p := by
    let c := ((sheafToPresheaf (smallEtaleTopology X) RingCat.{u}).mapIso
      ((EtaleRingedTopos.ringExtensionRestrictionIso X).app (structureSheaf X))).app (op A)
    exact ((spacesStructureSheaf X).obj.mapIso α.op ≪≫ c).isIso_hom
  have hq_iso : IsIso q := by
    let c := ((sheafToPresheaf (smallEtaleTopology X') RingCat.{u}).mapIso
      ((EtaleRingedTopos.ringExtensionRestrictionIso X').app (structureSheaf X'))).app (op B)
    exact ((spacesStructureSheaf X').obj.mapIso β.op ≪≫ c).isIso_hom
  intro y
  obtain ⟨b, hb⟩ := hsurj (p y)
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso q).surjective b
  refine ⟨sectionUnit i W U a r, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso p).injective
  exact (sectionUnit_chart i W U a A B α.hom β.hom g hw r).trans
    ((congrArg g.left.appTop hr).trans hb)

theorem closedStructureSheaf_structureMap_app_quotient
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    (U : spacesEtaleSite X) [IsAffine U.left] :
    ∃ e : (closedStructureSheaf i).obj.obj (op U) ⧸
        RingHom.ker ((closedStructureSheaf_structureMap i).hom.app (op U)).hom ≃+*
      (spacesStructureSheaf X).obj.obj (op U),
      ∀ x, e (Ideal.Quotient.mk _ x) =
        (closedStructureSheaf_structureMap i).hom.app (op U) x := by
  let φ := ((closedStructureSheaf_structureMap i).hom.app (op U)).hom
  let e := RingHom.quotientKerEquivOfSurjective (f := φ)
    (structureMap_app_surjective_via_affineLift i U)
  exact ⟨e, fun _ ↦ rfl⟩

/-- For a thickening of algebraic spaces, the canonical map from the inverse-image
structure sheaf to the structure sheaf is surjective on sections over every affine
object of the spaces-étale site. -/
@[stacks 05ZQ]
theorem closedStructureSheaf_structureMap_app_surjective
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    (U : spacesEtaleSite X) [IsAffine U.left] :
    Function.Surjective ((closedStructureSheaf_structureMap i).hom.app (op U)).hom :=
  by
    obtain ⟨e, he⟩ := closedStructureSheaf_structureMap_app_quotient i U
    intro y
    obtain ⟨q, hq⟩ := e.surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨x, (he x).symm.trans hq⟩

/-- A prescribed family of sections on an affine chart has simultaneous lifts.
This is a proposition about the actual structure map, not a choice of a section
of that map (which need not be a ring homomorphism). -/
theorem closedStructureSheaf_structureMap_app_lifts
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    (U : spacesEtaleSite X) [IsAffine U.left] {α : Type*}
    (s : α → (spacesStructureSheaf X).obj.obj (op U)) :
    ∃ s' : α → (closedStructureSheaf i).obj.obj (op U),
      ∀ a, (closedStructureSheaf_structureMap i).hom.app (op U) (s' a) = s a := by
  exact Classical.axiomOfChoice
    (fun a ↦ closedStructureSheaf_structureMap_app_surjective i U (s a))

end AlgebraicGeometry.AlgebraicSpace.Thickening
