module

public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# From morphisms of ringed sites to morphisms of ringed topoi

A morphism of ringed sites canonically presents a morphism of ringed topoi.  Its direct-image
structure map is converted to the canonical inverse-image form through the internal-ring
adjunction.  Thus downstream users receive a `RingedSite.ToposHom` without retaining auxiliary
Kan-extension or coefficient choices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}

/-- The type-valued inverse image of a morphism of ringed sites is left exact in every
coefficient universe containing the site universes. -/
theorem baseSheafPullbackPreservesFiniteLimits (f : X.Hom Y)
    [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
    [UnivLE.{max uY vX, w}] :
    PreservesFiniteLimits
      (f.sheafPullback (A := Type w)) := by
  letI := f.base_isContinuous
  letI : PreservesFiniteLimits
      (f.sheafPullback (A := Type (max uX uY vX vY))) :=
    f.sheafPullback_preservesFiniteLimits
  letI : PreservesFiniteLimits
      (f.sheafPullback (A := Type (max w uX uY vX vY))) :=
    Functor.sheafPullback_preservesFiniteLimits_ulift.{max uX uY vX vY, w}
      f.base Y.siteTopology X.siteTopology
  letI : X.siteTopology.PreservesSheafification
      uliftFunctor.{max uX uY vX vY, w} :=
    GrothendieckTopology.ulift_preservesSheafification_of_site_univLE.{uX, vX, w, max uX uY vX vY}
      X.siteTopology
  letI : (uliftFunctor.{max uX uY vX vY, w}).PreservesLeftKanExtensions
      f.base.op := by
    intro P
    letI : f.base.op.HasPointwiseLeftKanExtension P := fun U => by infer_instance
    infer_instance
  letI : PreservesFiniteLimits
      (sheafCompose Y.siteTopology uliftFunctor.{max uX uY vX vY, w}) :=
    sheafCompose_ulift_preservesFiniteLimits Y.siteTopology
  letI : ReflectsFiniteLimits
      (sheafCompose X.siteTopology uliftFunctor.{max uX uY vX vY, w}) :=
    sheafCompose_ulift_reflectsFiniteLimits X.siteTopology
  letI := comp_preservesFiniteLimits
    (sheafCompose Y.siteTopology uliftFunctor.{max uX uY vX vY, w})
    (f.sheafPullback (A := Type (max w uX uY vX vY)))
  letI := preservesFiniteLimits_of_natIso
    (Functor.sheafPullback.compSheafComposeIso f.base
      uliftFunctor.{max uX uY vX vY, w} Y.siteTopology X.siteTopology).symm
  exact preservesFiniteLimits_of_reflects_of_preserves
    (f.sheafPullback (A := Type w))
    (sheafCompose X.siteTopology uliftFunctor.{max uX uY vX vY, w})

/-- The canonical coefficient-forgetful comparison for the direct image presented by a
morphism of ringed sites. -/
noncomputable def toToposHomForgetIso (f : X.Hom Y)
    [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
    [UnivLE.{max uY vX, w}] :
    f.sheafPushforwardContinuous (A := RingCat.{w}) ⋙
        sheafCompose Y.siteTopology (forget RingCat.{w}) ≅
      sheafCompose X.siteTopology (forget RingCat.{w}) ⋙
        (@Functor.morphismOfTopoiInOfContinuous _ _ _ _ f.base
          Y.siteTopology X.siteTopology f.base_isContinuous inferInstance inferInstance
          (baseSheafPullbackPreservesFiniteLimits f)).pushforward :=
  Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- The direct-image presentation supplied by a morphism of ringed sites preserves the
canonical internal-ring operations. -/
theorem toToposIsRingCompatible (f : X.Hom Y)
    [hasX : X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [hasY : Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
    [UnivLE.{max uY vX, w}] :
    @ToposHom.Direct.IsRingCompatible X Y hasX hasY
      (@Functor.morphismOfTopoiInOfContinuous _ _ _ _ f.base
        Y.siteTopology X.siteTopology f.base_isContinuous inferInstance inferInstance
        (baseSheafPullbackPreservesFiniteLimits f))
      (f.sheafPushforwardContinuous (A := RingCat.{w}))
      (toToposHomForgetIso f) f.structureSheafMap := by
  let F := f.sheafPushforwardContinuous (A := Type w)
  letI : BraidedCategory (Sheaf X.siteTopology (Type w)) :=
    CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory X.siteTopology
  letI : BraidedCategory (Sheaf Y.siteTopology (Type w)) :=
    CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory Y.siteTopology
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  have hμ (A B : Sheaf X.siteTopology (Type w)) (U : Y.carrierᵒᵖ)
      (z : (MonoidalCategory.tensorObj (F.obj A) (F.obj B)).obj.obj U) :
      ((Functor.LaxMonoidal.μ F A B).hom.app U) z = z := by
    apply Prod.ext
    · exact congrArg (fun k => (k.hom.app U) z) (Functor.Monoidal.μ_fst F A B)
    · exact congrArg (fun k => (k.hom.app U) z) (Functor.Monoidal.μ_snd F A B)
  let O := underlyingStructureSheaf X
  refine { zero_hom := ?_, add_hom := ?_, one_hom := ?_, mul_hom := ?_ }
  · ext U x
    exact map_zero (f.structureSheafMap.hom.app U).hom
  · ext U x
    letI : Ring ((underlyingStructureSheaf Y).obj.obj U) := (Y.structureSheaf.obj.obj U).ring
    letI : Ring (O.obj.obj (f.base.op.obj U)) := (X.structureSheaf.obj.obj (f.base.op.obj U)).ring
    let a := (f.structureSheafMap.hom.app U).hom
    let x₁ : Y.structureSheaf.obj.obj U := x.1
    let x₂ : Y.structureSheaf.obj.obj U := x.2
    change a (x₁ + x₂) =
      (((Functor.LaxMonoidal.μ F O O).hom.app U) (a x₁, a x₂)).1 +
      (((Functor.LaxMonoidal.μ F O O).hom.app U) (a x₁, a x₂)).2
    rw [hμ]
    exact map_add a x₁ x₂
  · ext U x
    exact map_one (f.structureSheafMap.hom.app U).hom
  · ext U x
    letI : Ring ((underlyingStructureSheaf Y).obj.obj U) := (Y.structureSheaf.obj.obj U).ring
    letI : Ring (O.obj.obj (f.base.op.obj U)) := (X.structureSheaf.obj.obj (f.base.op.obj U)).ring
    let a := (f.structureSheafMap.hom.app U).hom
    let x₁ : Y.structureSheaf.obj.obj U := x.1
    let x₂ : Y.structureSheaf.obj.obj U := x.2
    change a (x₁ * x₂) =
      (((Functor.LaxMonoidal.μ F O O).hom.app U) (a x₁, a x₂)).1 *
      (((Functor.LaxMonoidal.μ F O O).hom.app U) (a x₁, a x₂)).2
    rw [hμ]
    exact map_mul a x₁ x₂


/-- The morphism of ringed topoi presented by a morphism of ringed sites, expressed using
the canonical ring-valued inverse image. -/
@[stacks 01D3 "site presentation"]
noncomputable def toToposHom (f : X.Hom Y)
    [hasX : X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [hasY : Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
    [UnivLE.{max uY vX, w}] : ToposHom X Y :=
  @ToposHom.ofDirectImage X Y hasX hasY
    (@Functor.morphismOfTopoiInOfContinuous _ _ _ _ f.base
      Y.siteTopology X.siteTopology f.base_isContinuous inferInstance inferInstance
      (baseSheafPullbackPreservesFiniteLimits f))
    (f.sheafPushforwardContinuous (A := RingCat.{w}))
    (toToposHomForgetIso f) f.structureSheafMap
    (toToposIsRingCompatible f)

set_option backward.isDefEq.respectTransparency false in
/-- The ring inverse image of the actual identity-site presentation is canonically
isomorphic to the identity. Both directions come from the specified adjunction,
not from selecting an inverse to its structure map. -/
noncomputable def idRingInverseImageIso (X : RingedSite.{uX, vX, w})
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [UnivLE.{max uX vX, w}] :
    (@Functor.morphismOfTopoiInOfContinuous _ _ _ _ (RingedSite.Hom.id X).base
      X.siteTopology X.siteTopology (RingedSite.Hom.id X).base_isContinuous
      inferInstance inferInstance
      (baseSheafPullbackPreservesFiniteLimits (RingedSite.Hom.id X))).ringInverseImage ≅
      𝟭 (Sheaf X.siteTopology RingCat.{w}) := by
  let f := @Functor.morphismOfTopoiInOfContinuous _ _ _ _ (RingedSite.Hom.id X).base
    X.siteTopology X.siteTopology (RingedSite.Hom.id X).base_isContinuous
    inferInstance inferInstance
    (baseSheafPullbackPreservesFiniteLimits (RingedSite.Hom.id X))
  letI : PreservesFiniteProducts f.pushforward :=
    LeftExactAdjunction.pushforwardPreservesFiniteProducts f
  let eR : f.internalRingDirectImage ≅
      𝟭 (CategoryTheory.Sheaf.InternalRing.RingObjects X.siteTopology) :=
    @Functor.mapRingOfFiniteProductsNatIso
      (Sheaf X.siteTopology (Type w)) _ _
        (CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory X.siteTopology)
      (Sheaf X.siteTopology (Type w)) _ _
        (CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory X.siteTopology)
      f.pushforward (𝟭 _) inferInstance inferInstance
      (Functor.sheafPushforwardContinuousId (Type w) X.siteTopology) ≪≫
    @Functor.mapRingOfFiniteProductsIdIso
      (Sheaf X.siteTopology (Type w)) _ _
        (CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory X.siteTopology)
  let eL : f.internalRingInverseImage ≅
      𝟭 (CategoryTheory.Sheaf.InternalRing.RingObjects X.siteTopology) :=
    Adjunction.leftAdjointUniq
      (f.internalRingAdjunction.ofNatIsoRight eR) Adjunction.id
  exact Functor.isoWhiskerLeft CategoryTheory.Sheaf.InternalRing.toInternal
      (Functor.isoWhiskerRight eL CategoryTheory.Sheaf.InternalRing.fromInternal) ≪≫
    CategoryTheory.Sheaf.InternalRing.toFromIso

/-- Compatibility of the explicit identity-site inverse-image comparison with
its specified structure map. This is an equality law, not an inverse-existence
certificate from which data are selected. -/
theorem idRingInverseImageIso_hom (X : RingedSite.{uX, vX, w})
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [UnivLE.{max uX vX, w}] :
    (idRingInverseImageIso X).hom.app X.structureSheaf =
      (RingedSite.Hom.id X).toToposHom.structureMap := by
  let f := @Functor.morphismOfTopoiInOfContinuous _ _ _ _ (RingedSite.Hom.id X).base
    X.siteTopology X.siteTopology (RingedSite.Hom.id X).base_isContinuous
    inferInstance inferInstance
    (baseSheafPullbackPreservesFiniteLimits (RingedSite.Hom.id X))
  letI : PreservesFiniteProducts f.pushforward :=
    LeftExactAdjunction.pushforwardPreservesFiniteProducts f
  let O := CategoryTheory.Sheaf.InternalRing.toInternal.obj X.structureSheaf
  let eR : f.internalRingDirectImage ≅
      𝟭 (CategoryTheory.Sheaf.InternalRing.RingObjects X.siteTopology) :=
    @Functor.mapRingOfFiniteProductsNatIso
      (Sheaf X.siteTopology (Type w)) _ _
        (CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory X.siteTopology)
      (Sheaf X.siteTopology (Type w)) _ _
        (CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory X.siteTopology)
      f.pushforward (𝟭 _) inferInstance inferInstance
      (Functor.sheafPushforwardContinuousId (Type w) X.siteTopology) ≪≫
    @Functor.mapRingOfFiniteProductsIdIso
      (Sheaf X.siteTopology (Type w)) _ _
        (CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory X.siteTopology)
  let m := RingedSite.ToposHom.Direct.internalMap f
    ((RingedSite.Hom.id X).sheafPushforwardContinuous (A := RingCat.{w}))
    (toToposHomForgetIso (RingedSite.Hom.id X))
    (RingedSite.Hom.id X).structureSheafMap
    (toToposIsRingCompatible (RingedSite.Hom.id X))
  have hm : m = eR.inv.app O := by
    apply RingObjCat.Hom.ext
    ext U x
    rfl
  let adj := f.internalRingAdjunction
  let eL := Adjunction.leftAdjointUniq (adj.ofNatIsoRight eR) Adjunction.id
  have heq : eL.hom.app O = (adj.homEquiv O O).symm m := by
    apply ((adj.ofNatIsoRight eR).homEquiv O O).injective
    calc
      _ = 𝟙 O := Adjunction.homEquiv_leftAdjointUniq_hom_app
        (adj.ofNatIsoRight eR) Adjunction.id O
      _ = _ := by
        erw [Adjunction.homEquiv_ofNatIsoRight_apply]
        rw [Equiv.apply_symm_apply, hm]
        exact (eR.inv_hom_id_app O).symm
  exact congrArg (fun h => CategoryTheory.Sheaf.InternalRing.fromInternal.map h ≫
    CategoryTheory.Sheaf.InternalRing.toFromIso.hom.app X.structureSheaf) heq

/-- An explicit inverse to the specified identity-site structure map. The inverse
is the canonical adjunction comparison above; only the two inverse laws use its
structure-map compatibility. -/
noncomputable def idStructureMapIso (X : RingedSite.{uX, vX, w})
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [UnivLE.{max uX vX, w}] :
    (RingedSite.Hom.id X).toToposHom.toTopos.ringInverseImage.obj X.structureSheaf ≅
      X.structureSheaf where
  hom := (RingedSite.Hom.id X).toToposHom.structureMap
  inv := (idRingInverseImageIso X).inv.app X.structureSheaf
  hom_inv_id := by
    rw [← idRingInverseImageIso_hom]
    exact (idRingInverseImageIso X).hom_inv_id_app X.structureSheaf
  inv_hom_id := by
    rw [← idRingInverseImageIso_hom]
    exact (idRingInverseImageIso X).inv_hom_id_app X.structureSheaf

section ContinuousRingComparison

open CategoryTheory.Sheaf.InternalRing

variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [UnivLE.{max uY vX, w}]

set_option backward.isDefEq.respectTransparency false in
/-- Continuous pushforward and the internal-ring pushforward agree on every
ring sheaf. Both component maps are the identity on sections. -/
noncomputable def pushforwardInternalIso (f : X.Hom Y) (S : Sheaf X.siteTopology RingCat.{w}) :
    toInternal.obj ((f.sheafPushforwardContinuous (A := RingCat.{w})).obj S) ≅
      f.toToposHom.toTopos.internalRingDirectImage.obj (toInternal.obj S) := by
  let fS : (RingedSite.ofRingSheaf X.siteTopology S).Hom
      (RingedSite.ofRingSheaf Y.siteTopology
        ((f.sheafPushforwardContinuous (A := RingCat.{w})).obj S)) := {
    base := f.base
    isMorphismOfSites := f.isMorphismOfSites
    structureSheafMap := 𝟙 _ }
  let A := toInternal.obj ((f.sheafPushforwardContinuous (A := RingCat.{w})).obj S)
  let B := f.toToposHom.toTopos.internalRingDirectImage.obj (toInternal.obj S)
  have h : @IsRingHom (Sheaf Y.siteTopology (Type w)) _ _ A.X B.X
      A.ringObj.toAddGrpObj.toAddMonObj B.ringObj.toAddGrpObj.toAddMonObj
      A.ringObj.toMonObj B.ringObj.toMonObj (𝟙 _) := toToposIsRingCompatible fS
  have h' : @IsRingHom (Sheaf Y.siteTopology (Type w)) _ _ B.X A.X
      B.ringObj.toAddGrpObj.toAddMonObj A.ringObj.toAddGrpObj.toAddMonObj
      B.ringObj.toMonObj A.ringObj.toMonObj (𝟙 _) := {
    zero_hom := by simpa using h.zero_hom.symm
    add_hom := by simpa using h.add_hom.symm
    one_hom := by simpa using h.one_hom.symm
    mul_hom := by simpa using h.mul_hom.symm }
  exact {
    hom := @RingObjCat.Hom.mk (Sheaf Y.siteTopology (Type w)) _ _ (sheafBraidedCategory Y.siteTopology) A B (𝟙 _) h
    inv := @RingObjCat.Hom.mk (Sheaf Y.siteTopology (Type w)) _ _ (sheafBraidedCategory Y.siteTopology) B A (𝟙 _) h'
    hom_inv_id := by apply RingObjCat.Hom.ext; ext U x; rfl
    inv_hom_id := by apply RingObjCat.Hom.ext; ext U x; rfl }
set_option backward.isDefEq.respectTransparency false in
/-- Reconstructing the internal direct image gives the actual continuous
ring-valued pushforward, through the specified identity on sections. -/
noncomputable def ringDirectImageContinuousIso (f : X.Hom Y) :
    f.sheafPushforwardContinuous (A := RingCat.{w}) ≅ f.toToposHom.toTopos.ringDirectImage :=
  NatIso.ofComponents
    (fun S => (toFromIso.app ((f.sheafPushforwardContinuous (A := RingCat.{w})).obj S)).symm ≪≫
      fromInternal.mapIso (pushforwardInternalIso f S))
    (by intro S T g; ext U x; rfl)
set_option backward.isDefEq.respectTransparency false in
/-- The canonical ring inverse image agrees with continuous site pullback.
The comparison is fixed by the two actual adjunctions and their direct-image
comparison, including both inverse maps. -/
noncomputable def ringInverseImageContinuousIso (f : X.Hom Y)
    [(f.sheafPushforwardContinuous (A := RingCat.{w})).IsRightAdjoint] :
    f.toToposHom.toTopos.ringInverseImage ≅ f.sheafPullback (A := RingCat.{w}) :=
  Adjunction.leftAdjointUniq
    (f.toToposHom.toTopos.ringAdjunction.ofNatIsoRight (ringDirectImageContinuousIso f).symm)
    (f.sheafAdjunctionContinuous (A := RingCat.{w}))

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the specified ring structure map is the inverse mate of the
original continuous direct-image map. -/
theorem toToposHom_forgetStructureMap (f : X.Hom Y) :
    (sheafCompose X.siteTopology (forget RingCat.{w})).map f.toToposHom.structureMap =
      (f.toToposHom.toTopos.adjunction.homEquiv
        (underlyingStructureSheaf Y) (underlyingStructureSheaf X)).symm
        ((sheafCompose Y.siteTopology (forget RingCat.{w})).map f.structureSheafMap) := by
  let τ := f.toToposHom.toTopos
  let a := (sheafCompose Y.siteTopology (forget RingCat.{w})).map f.structureSheafMap
  dsimp only [toToposHom, RingedSite.ToposHom.ofDirectImage,
    RingedSite.ToposHom.Direct.inverseStructureMap, RingedSite.ToposHom.Direct.inverseMap]
  simp only [MorphismOfTopoiIn.internalRingAdjunction,
    Functor.mapRingOfFiniteProductsAdjunction, Functor.mapRingAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  ext U x
  change (((τ.adjunction.homEquiv
    (underlyingStructureSheaf Y) (underlyingStructureSheaf X)).symm (a ≫ 𝟙 _)).hom.app U) x = _
  exact congrArg (fun k => (((τ.adjunction.homEquiv
    (underlyingStructureSheaf Y) (underlyingStructureSheaf X)).symm k).hom.app U) x)
    (Category.comp_id a)
set_option backward.isDefEq.respectTransparency false in
/-- The underlying inverse-image map of a site presentation is its actual
Type-valued adjunct. -/
theorem toToposHom_underlyingMap (f : X.Hom Y) :
    f.toToposHom.underlyingMap =
      (f.toToposHom.toTopos.adjunction.homEquiv _ _).symm
        ((sheafCompose Y.siteTopology (forget RingCat.{w})).map f.structureSheafMap) := by
  let τ := f.toToposHom.toTopos
  have hi : τ.ringInverseImageForgetIso.inv.app Y.structureSheaf = 𝟙 _ := by
    change τ.inverseImage.map (𝟙 (underlyingStructureSheaf Y)) = 𝟙 _
    exact τ.inverseImage.map_id _
  exact (congrArg (fun k => k ≫
    (sheafCompose X.siteTopology (forget RingCat.{w})).map f.toToposHom.structureMap) hi).trans
      ((Category.id_comp _).trans (toToposHom_forgetStructureMap f))
set_option backward.isDefEq.respectTransparency false in
/-- The canonical ring direct-image comparison carries the reconstructed
structure map back to the original site structure map. -/
theorem toToposHom_directStructureMap (f : X.Hom Y) :
    f.toToposHom.directStructureMap ≫ (ringDirectImageContinuousIso f).inv.app X.structureSheaf =
      f.structureSheafMap := by
  apply (sheafCompose Y.siteTopology (forget RingCat.{w})).map_injective
  change f.toToposHom.underlyingDirectImageMap =
    (sheafCompose Y.siteTopology (forget RingCat.{w})).map f.structureSheafMap
  exact (RingedSite.ToposHom.underlyingDirectImageMap_eq_adjunct f.toToposHom).trans
    ((congrArg (f.toToposHom.toTopos.adjunction.homEquiv _ _)
      (toToposHom_underlyingMap f)).trans (Equiv.apply_symm_apply _ _))

set_option backward.isDefEq.respectTransparency false in
/-- When the site functor has a specified left adjoint, precomposition by
its opposite followed by sheafification is the actual continuous sheaf pullback.
This construction works with the supplied coefficient sheafification. -/
noncomputable def sheafPullbackAdjunctionOfSiteAdjunction (f : X.Hom Y)
    (G : X.carrier ⥤ Y.carrier) (h : G ⊣ f.base)
    [HasWeakSheafify X.siteTopology RingCat.{w}] :
    (sheafToPresheaf Y.siteTopology RingCat.{w} ⋙
      (Functor.whiskeringLeft X.carrierᵒᵖ Y.carrierᵒᵖ RingCat.{w}).obj G.op ⋙
      presheafToSheaf X.siteTopology RingCat.{w}) ⊣
        f.sheafPushforwardContinuous (A := RingCat.{w}) := by
  let adj₀ := (h.op.whiskerLeft (C := RingCat.{w})).comp
    (sheafificationAdjunction X.siteTopology RingCat.{w})
  exact Adjunction.mkOfHomEquiv {
    homEquiv := fun A B => (adj₀.homEquiv A.obj B).trans
      ((fullyFaithfulSheafToPresheaf Y.siteTopology RingCat.{w}).homEquiv
        (X := A) (Y := (f.sheafPushforwardContinuous (A := RingCat.{w})).obj B)).symm
    homEquiv_naturality_left_symm := by
      intro A' A B m n
      change (adj₀.homEquiv _ _).symm (m.hom ≫ n.hom) = _
      exact adj₀.homEquiv_naturality_left_symm m.hom n.hom
    homEquiv_naturality_right := by
      intro A B B' m n
      apply (sheafToPresheaf Y.siteTopology RingCat.{w}).map_injective
      exact adj₀.homEquiv_naturality_right (X := A.obj) m n }

section SourceSheafification

variable [HasWeakSheafify X.siteTopology RingCat.{w}]

set_option backward.isDefEq.respectTransparency false in
omit [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}] [UnivLE.{max uY vX, w}] in
/-- The explicit Hom equivalence computes the raw ring-presheaf adjunct. -/
theorem sheafPullbackAdjunctionOfSiteAdjunction_homEquiv
    (f : X.Hom Y) (G : X.carrier ⥤ Y.carrier) (h : G ⊣ f.base)
    (A : Sheaf Y.siteTopology RingCat.{w}) (B : Sheaf X.siteTopology RingCat.{w})
    (k : (presheafToSheaf X.siteTopology RingCat.{w}).obj (G.op ⋙ A.obj) ⟶ B) :
    ((sheafPullbackAdjunctionOfSiteAdjunction f G h).homEquiv A B k).hom =
      ((h.op.whiskerLeft (C := RingCat.{w})).homEquiv A.obj B.obj)
        ((sheafificationAdjunction X.siteTopology RingCat.{w}).homEquiv _ B k) := by
  dsimp only [sheafPullbackAdjunctionOfSiteAdjunction]
  erw [Adjunction.mkOfHomEquiv_homEquiv]
  change (((h.op.whiskerLeft (C := RingCat.{w})).comp
    (sheafificationAdjunction X.siteTopology RingCat.{w})).homEquiv A.obj B) k = _
  erw [Adjunction.comp_homEquiv, Equiv.trans_apply]
set_option backward.isDefEq.respectTransparency false in
/-- The actual ring inverse image is the ring sheafification computed by a
specified left adjoint of the site functor. Both directions are the canonical
maps of the two implemented adjunctions. -/
noncomputable def ringInverseImageOfSiteAdjunctionIso
    (f : X.Hom Y) (G : X.carrier ⥤ Y.carrier) (h : G ⊣ f.base) :
    (sheafToPresheaf Y.siteTopology RingCat.{w} ⋙
      (Functor.whiskeringLeft X.carrierᵒᵖ Y.carrierᵒᵖ RingCat.{w}).obj G.op ⋙
      presheafToSheaf X.siteTopology RingCat.{w}) ≅ f.toToposHom.toTopos.ringInverseImage :=
  Adjunction.leftAdjointUniq (sheafPullbackAdjunctionOfSiteAdjunction f G h)
    (f.toToposHom.toTopos.ringAdjunction.ofNatIsoRight (ringDirectImageContinuousIso f).symm)
set_option backward.isDefEq.respectTransparency false in
/-- The actual coefficient map from the raw inverse-image presheaf to the
canonical ring inverse image. It is the sheafification unit followed by the
specified adjunction comparison. -/
noncomputable def ringInverseImagePresheafUnit
    (f : X.Hom Y) (G : X.carrier ⥤ Y.carrier) (h : G ⊣ f.base)
    (A : Sheaf Y.siteTopology RingCat.{w}) :
    G.op ⋙ A.obj ⟶ (f.toToposHom.toTopos.ringInverseImage.obj A).obj :=
  toSheafify X.siteTopology (G.op ⋙ A.obj) ≫
    ((ringInverseImageOfSiteAdjunctionIso f G h).hom.app A).hom
variable [X.siteTopology.WEqualsLocallyBijective RingCat.{w}]
set_option backward.isDefEq.respectTransparency false in
theorem ringInverseImagePresheafUnit_isLocallyInjective (f : X.Hom Y) (G : X.carrier ⥤ Y.carrier) (h : G ⊣ f.base)
    (A : Sheaf Y.siteTopology RingCat.{w}) :
    Presheaf.IsLocallyInjective X.siteTopology (ringInverseImagePresheafUnit f G h A) := by
  unfold ringInverseImagePresheafUnit
  infer_instance
set_option backward.isDefEq.respectTransparency false in
theorem ringInverseImagePresheafUnit_isLocallySurjective (f : X.Hom Y) (G : X.carrier ⥤ Y.carrier) (h : G ⊣ f.base)
    (A : Sheaf Y.siteTopology RingCat.{w}) :
    Presheaf.IsLocallySurjective X.siteTopology (ringInverseImagePresheafUnit f G h A) := by
  unfold ringInverseImagePresheafUnit
  infer_instance

set_option backward.isDefEq.respectTransparency false in
omit [X.siteTopology.WEqualsLocallyBijective RingCat.{w}] in
/-- The raw coefficient map and the actual inverse-image structure map have
exactly the original site's adjunct as their composite. -/
theorem ringInverseImagePresheafUnit_comp_structureMap
    (f : X.Hom Y) (G : X.carrier ⥤ Y.carrier) (h : G ⊣ f.base) :
    ringInverseImagePresheafUnit f G h Y.structureSheaf ≫
        f.toToposHom.structureMap.hom =
      ((h.op.whiskerLeft (C := RingCat.{w})).homEquiv _ _).symm f.structureSheafMap.hom := by
  let a := sheafPullbackAdjunctionOfSiteAdjunction f G h
  let b := f.toToposHom.toTopos.ringAdjunction.ofNatIsoRight (ringDirectImageContinuousIso f).symm
  let e := ringInverseImageOfSiteAdjunctionIso f G h
  let γ := f.toToposHom.structureMap
  have heq : (a.homEquiv _ _) (e.hom.app Y.structureSheaf ≫ γ) = f.structureSheafMap := by
    calc
      _ = (a.homEquiv _ _) (e.hom.app Y.structureSheaf) ≫
          (f.sheafPushforwardContinuous (A := RingCat.{w})).map γ :=
        a.homEquiv_naturality_right _ _
      _ = b.unit.app Y.structureSheaf ≫
          (f.sheafPushforwardContinuous (A := RingCat.{w})).map γ :=
        congrArg (fun k => k ≫ (f.sheafPushforwardContinuous (A := RingCat.{w})).map γ)
          (Adjunction.homEquiv_leftAdjointUniq_hom_app a b Y.structureSheaf)
      _ = (b.homEquiv _ _) γ := (b.homEquiv_unit _ _ γ).symm
      _ = f.structureSheafMap :=
        (Adjunction.homEquiv_ofNatIsoRight_apply f.toToposHom.toTopos.ringAdjunction
          (ringDirectImageContinuousIso f).symm γ).trans (toToposHom_directStructureMap f)
  apply ((h.op.whiskerLeft (C := RingCat.{w})).homEquiv _ _).injective
  change ((h.op.whiskerLeft (C := RingCat.{w})).homEquiv _ _)
      ((sheafificationAdjunction X.siteTopology RingCat.{w}).homEquiv _ _
        (e.hom.app Y.structureSheaf ≫ γ)) = _
  exact (sheafPullbackAdjunctionOfSiteAdjunction_homEquiv f G h
    Y.structureSheaf X.structureSheaf _).symm.trans
      ((congrArg (fun k : Y.structureSheaf ⟶
        (f.sheafPushforwardContinuous (A := RingCat.{w})).obj X.structureSheaf => k.hom) heq).trans
        (Equiv.apply_symm_apply _ _).symm)

end SourceSheafification

end ContinuousRingComparison

-- Every component map is fixed by the continuous site presentation and the actual
-- adjunctions; the comparison laws above are proved.

end RingedSite.Hom
