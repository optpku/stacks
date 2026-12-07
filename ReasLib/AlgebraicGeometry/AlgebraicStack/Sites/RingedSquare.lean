module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.CatCommSq
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square
public import ReasLib.CategoryTheory.Sites.BeckChevalley
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.RingedMorphism

/-!
# Functoriality squares of lisse-étale and flat-fppf ringed topoi

A smooth (resp. flat) morphism of algebraic stacks fills a commutative square of
ringed topoi whose horizontal edges are the restricted-site inclusions and
whose vertical edges are the restricted and associated morphisms. The mixed
identities `f'_*(g')⁻¹ ≅ g⁻¹ f_*` and `g'_!(f')⁻¹ ≅ f⁻¹ g_!` are the
Beck-Chevalley isomorphism of that square and its left-adjoint mate.
The explicit existence hypotheses express the bounded-site size convention.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor
open FiberedCategoryOver.Groupoids
open RingedSite.ToposHom
open scoped Bicategory MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

section StructureMapComputations

open RingedSite

-- These computations compare the canonical internal-ring adjunction with the
-- presheaf Ran adjunction used by the specified pushforward comparisons.
variable {A B C : RingedSite.{u + 1, u, u}}
variable [A.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable [B.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable [C.siteTopology.HasSheafCompose (forget RingCat.{u})]
private theorem ringedSquare_forget_fromInternal_map {R T : Sheaf.InternalRing.RingObjects A.siteTopology}
    (φ : R ⟶ T) :
    (sheafCompose A.siteTopology (forget RingCat.{u})).map
      (Sheaf.InternalRing.fromInternal.map φ) =
        (Sheaf.InternalRing.RingObjects.forget A.siteTopology).map φ := by
  rfl
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem ringedSquare_underlyingMap_comp (f : ToposHom A B) (g : ToposHom B C) :
    (comp f g).underlyingMap = f.toTopos.inverseImage.map g.underlyingMap ≫ f.underlyingMap := by
  simp [underlyingMap, MorphismOfTopoiIn.ringInverseImageCompIso,
    MorphismOfTopoiIn.ringInverseImageForgetIso,
    MorphismOfTopoiIn.internalRingInverseImageCompIso,
    Functor.mapRingOfFiniteProductsCompIso, Functor.mapRingBraidedIso,
    Functor.mapRingCompIso, Functor.mapRingOfFiniteProductsNatIso,
    Functor.mapRingNatIso, LeftExactAdjunction.compInverseImageIso,
    ringedSquare_forget_fromInternal_map, Sheaf.InternalRing.RingObjects.forget,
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

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem ringedSquare_cocontinuous_underlyingMap (G : A.carrier ⥤ B.carrier) [G.IsCocontinuous A.siteTopology B.siteTopology]
    [HasSheafify A.siteTopology (Type u)]
    [∀ P : A.carrierᵒᵖ ⥤ Type u, G.op.HasPointwiseRightKanExtension P]
    (η : G.op ⋙ B.structureSheaf.obj ⟶ A.structureSheaf.obj) :
    (Cocontinuous.toRingedTopos G η).underlyingMap =
      Cocontinuous.underlyingStructureMap G η := by
  change (Cocontinuous.toTopos G).ringInverseImageForgetIso.inv.app B.structureSheaf ≫
    ((Cocontinuous.toTopos G).ringInverseImageForgetIso.hom.app B.structureSheaf ≫
      Cocontinuous.underlyingStructureMap G η) = _
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem ringedSquare_cocontinuous_directStructureMap_hom (G : A.carrier ⥤ B.carrier) [G.IsCocontinuous A.siteTopology B.siteTopology]
    [HasSheafify A.siteTopology (Type u)]
    [∀ P : A.carrierᵒᵖ ⥤ Type u, G.op.HasPointwiseRightKanExtension P]
    (η : G.op ⋙ B.structureSheaf.obj ⟶ A.structureSheaf.obj) :
    (Cocontinuous.toRingedTopos G η).underlyingDirectImageMap.hom =
      (G.op.ranAdjunction (Type u)).homEquiv _ _ (Functor.whiskerRight η (forget RingCat.{u})) := by
  erw [underlyingDirectImageMap_eq_adjunct, ringedSquare_cocontinuous_underlyingMap]
  change (((G.sheafPullbackCocontinuousAdjunction A.siteTopology B.siteTopology).homEquiv _ _)
    (Cocontinuous.underlyingStructureMap G η)).hom = _
  erw [Functor.sheafPullbackCocontinuousAdjunction,
    Adjunction.restrictFullyFaithful_homEquiv_apply]
  dsimp
  change (((G.op.ranAdjunction (Type u)).comp
      (sheafificationAdjunction A.siteTopology (Type u))).unit.app _ ≫
      G.op.ran.map (𝟙 _) ≫ G.op.ran.map (Cocontinuous.underlyingStructureMap G η).hom ≫ 𝟙 _) = _
  simp only [CategoryTheory.Functor.map_id, Category.assoc, Category.id_comp, Category.comp_id]
  repeat first
  | erw [Category.id_comp]
  | erw [Category.comp_id]
  change (((G.op.ranAdjunction (Type u)).comp
    (sheafificationAdjunction A.siteTopology (Type u))).homEquiv _ _)
      (Cocontinuous.underlyingStructureMap G η) = _
  erw [Adjunction.comp_homEquiv]
  simp only [Cocontinuous.underlyingStructureMap, Equiv.trans_apply]
  exact congrArg ((G.op.ranAdjunction (Type u)).homEquiv _ _)
    (((sheafificationAdjunction A.siteTopology (Type u)).homEquiv _ _).apply_symm_apply _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem ringedSquare_underlyingDirectImageMap_comp (f : ToposHom A B) (g : ToposHom B C) :
    (comp f g).underlyingDirectImageMap =
      g.underlyingDirectImageMap ≫ g.toTopos.pushforward.map f.underlyingDirectImageMap := by
  erw [underlyingDirectImageMap_eq_adjunct, ringedSquare_underlyingMap_comp]
  change ((g.toTopos.adjunction.comp f.toTopos.adjunction).homEquiv _ _) _ = _
  erw [Adjunction.comp_homEquiv]
  change (g.toTopos.adjunction.homEquiv _ _)
    ((f.toTopos.adjunction.homEquiv _ _)
      (f.toTopos.inverseImage.map g.underlyingMap ≫ f.underlyingMap)) = _
  erw [f.toTopos.adjunction.homEquiv_naturality_left,
    g.toTopos.adjunction.homEquiv_naturality_right,
    ← underlyingDirectImageMap_eq_adjunct, ← underlyingDirectImageMap_eq_adjunct]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem ringedSquare_comm_of_underlying {f g : ToposHom A B}
    (α : f.toTopos.pushforward ⟶ g.toTopos.pushforward)
    (h : f.underlyingDirectImageMap ≫ α.app (RingedSite.Hom.underlyingStructureSheaf A) =
      g.underlyingDirectImageMap) :
    f.directStructureMap ≫ (MorphismOfTopoiIn.ringDirectImageNatTrans α).app A.structureSheaf =
      g.directStructureMap := by
  let F := sheafCompose B.siteTopology (forget RingCat.{u})
  apply F.map_injective
  apply (cancel_mono (g.toTopos.ringDirectImageForgetIso.hom.app A.structureSheaf)).1
  erw [Functor.map_comp, Category.assoc,
    ← MorphismOfTopoiIn.ringDirectImageNatTrans_forget α A.structureSheaf,
    ← Category.assoc]
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem ringedSquare_cocontinuous_comp_directStructureMap_hom (G : A.carrier ⥤ B.carrier) (H : B.carrier ⥤ C.carrier)
    [G.IsCocontinuous A.siteTopology B.siteTopology]
    [H.IsCocontinuous B.siteTopology C.siteTopology]
    [HasSheafify A.siteTopology (Type u)] [HasSheafify B.siteTopology (Type u)]
    [∀ P : A.carrierᵒᵖ ⥤ Type u, G.op.HasPointwiseRightKanExtension P]
    [∀ P : B.carrierᵒᵖ ⥤ Type u, H.op.HasPointwiseRightKanExtension P]
    (η : G.op ⋙ B.structureSheaf.obj ⟶ A.structureSheaf.obj)
    (θ : H.op ⋙ C.structureSheaf.obj ⟶ B.structureSheaf.obj) :
    (comp (Cocontinuous.toRingedTopos G η)
      (Cocontinuous.toRingedTopos H θ)).underlyingDirectImageMap.hom =
    (H.op.ranAdjunction (Type u)).homEquiv _ _
      ((G.op.ranAdjunction (Type u)).homEquiv _ _
        (Functor.whiskerLeft G.op (Functor.whiskerRight θ (forget RingCat.{u})) ≫
          Functor.whiskerRight η (forget RingCat.{u}))) := by
  erw [ringedSquare_underlyingDirectImageMap_comp]
  change (Cocontinuous.toRingedTopos H θ).underlyingDirectImageMap.hom ≫
    H.op.ran.map (Cocontinuous.toRingedTopos G η).underlyingDirectImageMap.hom = _
  erw [ringedSquare_cocontinuous_directStructureMap_hom, ringedSquare_cocontinuous_directStructureMap_hom,
    ← Adjunction.homEquiv_naturality_right]
  congr 1
  exact ((G.op.ranAdjunction (Type u)).homEquiv_naturality_left
    (Functor.whiskerRight θ (forget RingCat.{u}))
    (Functor.whiskerRight η (forget RingCat.{u}))).symm

end StructureMapComputations

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable [AlgebraicStack X] [AlgebraicStack Y]

/-- The site square `ι_X ≫ toFunctor f ≅ lisseEtaleMap f ≫ ι_Y` in the
`CatCommSq` packing used by Beck-Chevalley. -/
@[implicit_reducible]
def lisseEtaleBeckChevalleySquare (f : X ⟶ Y) [Smooth f] :
    CatCommSq (lisseEtaleInclusion X) (lisseEtaleMap f) (toFunctor f)
      (lisseEtaleInclusion Y) where
  iso := (lisseEtaleMap_comp_ι f).symm

/-- The stored isomorphism of `lisseEtaleBeckChevalleySquare` is
`(lisseEtaleMap_comp_ι f).symm`. -/
theorem lisseEtaleBeckChevalleySquare_iso (f : X ⟶ Y) [Smooth f] :
    (lisseEtaleBeckChevalleySquare f).iso = (lisseEtaleMap_comp_ι f).symm :=
  rfl

/-- The canonical Sites comparison `g⁻¹ f_* ⟶ f'_*(g')⁻¹` of the lisse-étale
functoriality square. -/
def lisseEtalePushforwardRestrictionComparison (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P] :
    (toFunctor f).sheafPushforwardCocontinuous (Type u)
        X.etaleTopology Y.etaleTopology ⋙
      (lisseEtaleInclusion Y).sheafPushforwardContinuous (Type u)
        (lisseEtaleTopology Y) Y.etaleTopology ⟶
      (lisseEtaleInclusion X).sheafPushforwardContinuous (Type u)
        (lisseEtaleTopology X) X.etaleTopology ⋙
        (lisseEtaleMap f).sheafPushforwardCocontinuous (Type u)
          (lisseEtaleTopology X) (lisseEtaleTopology Y) :=
  CatCommSq.BeckChevalley.comparison.{u} (lisseEtaleTopology X) X.etaleTopology
    (lisseEtaleTopology Y) Y.etaleTopology (lisseEtaleBeckChevalleySquare f)

/-- `lisseEtalePushforwardRestrictionComparison` is the Beck-Chevalley
comparison of `lisseEtaleBeckChevalleySquare`. -/
theorem lisseEtalePushforwardRestrictionComparison_eq (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P] :
    lisseEtalePushforwardRestrictionComparison f =
      CatCommSq.BeckChevalley.comparison.{u} (lisseEtaleTopology X) X.etaleTopology
        (lisseEtaleTopology Y) Y.etaleTopology (lisseEtaleBeckChevalleySquare f) :=
  rfl

/-- The canonical lisse-étale comparison `g⁻¹ f_* ⟶ f'_*(g')⁻¹` is an
isomorphism. -/
instance lisseEtalePushforwardRestrictionComparison.instIsIso
    (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P] :
    IsIso (lisseEtalePushforwardRestrictionComparison f) :=
  sorry

/-- The mixed identity `f'_*(g')⁻¹ ≅ g⁻¹ f_*` of lisse-étale functoriality. -/
def lisseEtalePushforwardRestrictionIso (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P] :
    (lisseEtaleInclusion X).sheafPushforwardContinuous (Type u)
        (lisseEtaleTopology X) X.etaleTopology ⋙
      (lisseEtaleMap f).sheafPushforwardCocontinuous (Type u)
        (lisseEtaleTopology X) (lisseEtaleTopology Y) ≅
      (toFunctor f).sheafPushforwardCocontinuous (Type u)
        X.etaleTopology Y.etaleTopology ⋙
        (lisseEtaleInclusion Y).sheafPushforwardContinuous (Type u)
          (lisseEtaleTopology Y) Y.etaleTopology :=
  (asIso (lisseEtalePushforwardRestrictionComparison f)).symm

/-- `lisseEtalePushforwardRestrictionIso` is the inverse of the canonical
Beck-Chevalley comparison. -/
theorem lisseEtalePushforwardRestrictionIso_eq (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P] :
    lisseEtalePushforwardRestrictionIso f =
      (asIso (lisseEtalePushforwardRestrictionComparison f)).symm :=
  rfl

/-- Direct images around the lisse-étale functoriality square are canonically
isomorphic by composition of cocontinuous pushforwards. -/
def lisseEtaleFunctorialSquare_homIso (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (lisseEtaleTopology Y) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f ⋙ lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [(lisseEtaleTopology Y).HasSheafCompose (forget RingCat.{u})]
    [Y.etaleTopology.HasSheafCompose (forget RingCat.{u})] :
    (comp (lisseEtaleRingedToposHom X) (toFunctor.etaleRingedToposHom f)).toTopos.pushforward ≅
      (comp (lisseEtaleMap.ringedToposHom f) (lisseEtaleRingedToposHom Y)).toTopos.pushforward :=
  sheafPushforwardCocontinuousComp' (lisseEtaleTopology X) X.etaleTopology Y.etaleTopology
      (lisseEtaleInclusion X) (toFunctor f) (lisseEtaleMap_comp_ι f).symm ≪≫
    (sheafPushforwardCocontinuousComp (lisseEtaleTopology X) (lisseEtaleTopology Y)
      Y.etaleTopology (lisseEtaleMap f) (lisseEtaleInclusion Y)).symm

/-- `lisseEtaleFunctorialSquare_homIso` is the composite of the upper-right
comparison along `(lisseEtaleMap_comp_ι f).symm` with the inverse of the
composite-pushforward identification of `lisseEtaleMap f` and
`lisseEtaleInclusion Y`. -/
theorem lisseEtaleFunctorialSquare_homIso_eq (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (lisseEtaleTopology Y) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f ⋙ lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [(lisseEtaleTopology Y).HasSheafCompose (forget RingCat.{u})]
    [Y.etaleTopology.HasSheafCompose (forget RingCat.{u})] :
    lisseEtaleFunctorialSquare_homIso f =
      sheafPushforwardCocontinuousComp' (lisseEtaleTopology X) X.etaleTopology
          Y.etaleTopology (lisseEtaleInclusion X) (toFunctor f)
          (lisseEtaleMap_comp_ι f).symm ≪≫
        (sheafPushforwardCocontinuousComp (lisseEtaleTopology X)
          (lisseEtaleTopology Y) Y.etaleTopology (lisseEtaleMap f)
          (lisseEtaleInclusion Y)).symm :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `lisseEtaleFunctorialSquare_homIso` with ring-valued
direct-image structure maps. -/
theorem lisseEtaleFunctorialSquare_homIso_comm (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (lisseEtaleTopology Y) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f ⋙ lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [(lisseEtaleTopology Y).HasSheafCompose (forget RingCat.{u})]
    [Y.etaleTopology.HasSheafCompose (forget RingCat.{u})] :
    (comp (lisseEtaleRingedToposHom X)
          (toFunctor.etaleRingedToposHom f)).directStructureMap ≫
        (MorphismOfTopoiIn.ringDirectImageNatTrans
          (lisseEtaleFunctorialSquare_homIso f).hom).app
          (lisseEtaleRingedSite X).structureSheaf =
      (comp (lisseEtaleMap.ringedToposHom f)
        (lisseEtaleRingedToposHom Y)).directStructureMap := by
  apply ringedSquare_comm_of_underlying
  change _ ≫ (((sheafPushforwardCocontinuousComp' (lisseEtaleTopology X) X.etaleTopology Y.etaleTopology
    (lisseEtaleInclusion X) (toFunctor f) (lisseEtaleMap_comp_ι f).symm).hom.app
      (RingedSite.Hom.underlyingStructureSheaf (lisseEtaleRingedSite X))) ≫
    ((sheafPushforwardCocontinuousComp (lisseEtaleTopology X) (lisseEtaleTopology Y) Y.etaleTopology
      (lisseEtaleMap f) (lisseEtaleInclusion Y)).inv.app _)) = _
  erw [← Category.assoc]
  apply (cancel_mono ((sheafPushforwardCocontinuousComp (lisseEtaleTopology X)
    (lisseEtaleTopology Y) Y.etaleTopology (lisseEtaleMap f) (lisseEtaleInclusion Y)).hom.app
      (RingedSite.Hom.underlyingStructureSheaf (lisseEtaleRingedSite X)))).1
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  apply Sheaf.hom_ext
  simp only [← Category.assoc]
  change (comp (lisseEtaleRingedToposHom X) (toFunctor.etaleRingedToposHom f)).underlyingDirectImageMap.hom ≫ _ =
    (comp (lisseEtaleMap.ringedToposHom f) (lisseEtaleRingedToposHom Y)).underlyingDirectImageMap.hom ≫ _
  erw [ringedSquare_cocontinuous_comp_directStructureMap_hom, ringedSquare_cocontinuous_comp_directStructureMap_hom]
  erw [sheafPushforwardCocontinuousComp'_homEquiv,
    sheafPushforwardCocontinuousComp_homEquiv]
  congr 1

/-- The commutative square of ringed topoi for a smooth morphism of algebraic
stacks, with edges `g'`, `f'`, `f`, and `g`. -/
def lisseEtaleFunctorialSquare (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (lisseEtaleTopology Y) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f ⋙ lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [(lisseEtaleTopology Y).HasSheafCompose (forget RingCat.{u})]
    [Y.etaleTopology.HasSheafCompose (forget RingCat.{u})] :
    CommSquare (lisseEtaleRingedSite X) (etaleRingedSite X)
      (lisseEtaleRingedSite Y) (etaleRingedSite Y) where
  upper := lisseEtaleRingedToposHom X
  left := lisseEtaleMap.ringedToposHom f
  right := toFunctor.etaleRingedToposHom f
  lower := lisseEtaleRingedToposHom Y
  cell :=
    { homIso := lisseEtaleFunctorialSquare_homIso f
      comm := lisseEtaleFunctorialSquare_homIso_comm f }

/-- The upper edge of `lisseEtaleFunctorialSquare` is the lisse-étale inclusion
of `X`. -/
theorem lisseEtaleFunctorialSquare_upper (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (lisseEtaleTopology Y) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f ⋙ lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [(lisseEtaleTopology Y).HasSheafCompose (forget RingCat.{u})]
    [Y.etaleTopology.HasSheafCompose (forget RingCat.{u})] :
    (lisseEtaleFunctorialSquare f).upper = lisseEtaleRingedToposHom X :=
  rfl

/-- The left edge of `lisseEtaleFunctorialSquare` is the restricted morphism
`f'`. -/
theorem lisseEtaleFunctorialSquare_left (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (lisseEtaleTopology Y) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f ⋙ lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [(lisseEtaleTopology Y).HasSheafCompose (forget RingCat.{u})]
    [Y.etaleTopology.HasSheafCompose (forget RingCat.{u})] :
    (lisseEtaleFunctorialSquare f).left = lisseEtaleMap.ringedToposHom f :=
  rfl

/-- The right edge of `lisseEtaleFunctorialSquare` is the associated-étale
morphism of `f`. -/
theorem lisseEtaleFunctorialSquare_right (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (lisseEtaleTopology Y) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f ⋙ lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [(lisseEtaleTopology Y).HasSheafCompose (forget RingCat.{u})]
    [Y.etaleTopology.HasSheafCompose (forget RingCat.{u})] :
    (lisseEtaleFunctorialSquare f).right = toFunctor.etaleRingedToposHom f :=
  rfl

/-- The lower edge of `lisseEtaleFunctorialSquare` is the lisse-étale inclusion
of `Y`. -/
theorem lisseEtaleFunctorialSquare_lower (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (lisseEtaleTopology Y) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f ⋙ lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [(lisseEtaleTopology Y).HasSheafCompose (forget RingCat.{u})]
    [Y.etaleTopology.HasSheafCompose (forget RingCat.{u})] :
    (lisseEtaleFunctorialSquare f).lower = lisseEtaleRingedToposHom Y :=
  rfl

/-- The stored `2`-cell of `lisseEtaleFunctorialSquare` is
`lisseEtaleFunctorialSquare_homIso`. -/
theorem lisseEtaleFunctorialSquare_homIso_eq_cell (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (lisseEtaleTopology Y) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f ⋙ lisseEtaleInclusion Y).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [(lisseEtaleTopology Y).HasSheafCompose (forget RingCat.{u})]
    [Y.etaleTopology.HasSheafCompose (forget RingCat.{u})] :
    (lisseEtaleFunctorialSquare f).cell.homIso =
      lisseEtaleFunctorialSquare_homIso f :=
  rfl

/-- The mixed identity `g'_!(f')⁻¹ ≅ f⁻¹ g_!` of lisse-étale functoriality, as
the left-adjoint mate of `lisseEtalePushforwardRestrictionIso`. -/
def lisseEtaleLowerShriekInverseImageIso (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify Y.etaleTopology (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasLeftKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasLeftKanExtension P] :
    (lisseEtaleMap f).sheafPullbackCocontinuous (Type u)
        (lisseEtaleTopology X) (lisseEtaleTopology Y) ⋙
      lisseEtaleLowerShriek X ≅
      lisseEtaleLowerShriek Y ⋙
        (toFunctor f).sheafPullbackCocontinuous (Type u)
          X.etaleTopology Y.etaleTopology :=
  Adjunction.leftAdjointUniq
    ((((lisseEtaleMap f).sheafPullbackCocontinuousAdjunction
            (lisseEtaleTopology X) (lisseEtaleTopology Y)).comp
        (lisseEtaleLowerShriek.adjunction X)).ofNatIsoRight
      (lisseEtalePushforwardRestrictionIso f))
    ((lisseEtaleLowerShriek.adjunction Y).comp
      ((toFunctor f).sheafPullbackCocontinuousAdjunction
        X.etaleTopology Y.etaleTopology))

/-- `lisseEtaleLowerShriekInverseImageIso` is the left-adjoint uniqueness
isomorphism of the two adjunctions identified by
`lisseEtalePushforwardRestrictionIso`. -/
theorem lisseEtaleLowerShriekInverseImageIso_eq (f : X ⟶ Y) [Smooth f]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [HasSheafify X.etaleTopology (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify Y.etaleTopology (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion X).op.HasLeftKanExtension P]
    [∀ P : (lisseEtaleSite Y)ᵒᵖ ⥤ Type u, (lisseEtaleInclusion Y).op.HasLeftKanExtension P] :
    lisseEtaleLowerShriekInverseImageIso f =
      Adjunction.leftAdjointUniq
        ((((lisseEtaleMap f).sheafPullbackCocontinuousAdjunction
                (lisseEtaleTopology X) (lisseEtaleTopology Y)).comp
            (lisseEtaleLowerShriek.adjunction X)).ofNatIsoRight
          (lisseEtalePushforwardRestrictionIso f))
        ((lisseEtaleLowerShriek.adjunction Y).comp
          ((toFunctor f).sheafPullbackCocontinuousAdjunction
            X.etaleTopology Y.etaleTopology)) :=
  rfl

/-- The site square `ι_X ≫ toFunctor f ≅ flatFppfMap f ≫ ι_Y` in the
`CatCommSq` packing used by Beck-Chevalley. -/
@[implicit_reducible]
def flatFppfBeckChevalleySquare (f : X ⟶ Y) [Flat f] :
    CatCommSq (flatFppfInclusion X) (flatFppfMap f) (toFunctor f)
      (flatFppfInclusion Y) where
  iso := (flatFppfMap_comp_ι f).symm

/-- The stored isomorphism of `flatFppfBeckChevalleySquare` is
`(flatFppfMap_comp_ι f).symm`. -/
theorem flatFppfBeckChevalleySquare_iso (f : X ⟶ Y) [Flat f] :
    (flatFppfBeckChevalleySquare f).iso = (flatFppfMap_comp_ι f).symm :=
  rfl

/-- The canonical Sites comparison `g⁻¹ f_* ⟶ f'_*(g')⁻¹` of the flat-fppf
functoriality square. -/
def flatFppfPushforwardRestrictionComparison (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P] :
    (toFunctor f).sheafPushforwardCocontinuous (Type u)
        (inheritedFppfTopology X) (inheritedFppfTopology Y) ⋙
      (flatFppfInclusion Y).sheafPushforwardContinuous (Type u)
        (flatFppfTopology Y) (inheritedFppfTopology Y) ⟶
      (flatFppfInclusion X).sheafPushforwardContinuous (Type u)
        (flatFppfTopology X) (inheritedFppfTopology X) ⋙
        (flatFppfMap f).sheafPushforwardCocontinuous (Type u)
          (flatFppfTopology X) (flatFppfTopology Y) :=
  CatCommSq.BeckChevalley.comparison.{u} (flatFppfTopology X) (inheritedFppfTopology X)
    (flatFppfTopology Y) (inheritedFppfTopology Y) (flatFppfBeckChevalleySquare f)

/-- `flatFppfPushforwardRestrictionComparison` is the Beck-Chevalley comparison
of `flatFppfBeckChevalleySquare`. -/
theorem flatFppfPushforwardRestrictionComparison_eq (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P] :
    flatFppfPushforwardRestrictionComparison f =
      CatCommSq.BeckChevalley.comparison.{u} (flatFppfTopology X)
        (inheritedFppfTopology X) (flatFppfTopology Y)
        (inheritedFppfTopology Y) (flatFppfBeckChevalleySquare f) :=
  rfl

/-- The canonical flat-fppf comparison `g⁻¹ f_* ⟶ f'_*(g')⁻¹` is an
isomorphism. -/
instance flatFppfPushforwardRestrictionComparison.instIsIso
    (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P] :
    IsIso (flatFppfPushforwardRestrictionComparison f) :=
  sorry

/-- The mixed identity `f'_*(g')⁻¹ ≅ g⁻¹ f_*` of flat-fppf functoriality. -/
def flatFppfPushforwardRestrictionIso (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P] :
    (flatFppfInclusion X).sheafPushforwardContinuous (Type u)
        (flatFppfTopology X) (inheritedFppfTopology X) ⋙
      (flatFppfMap f).sheafPushforwardCocontinuous (Type u)
        (flatFppfTopology X) (flatFppfTopology Y) ≅
      (toFunctor f).sheafPushforwardCocontinuous (Type u)
        (inheritedFppfTopology X) (inheritedFppfTopology Y) ⋙
        (flatFppfInclusion Y).sheafPushforwardContinuous (Type u)
          (flatFppfTopology Y) (inheritedFppfTopology Y) :=
  (asIso (flatFppfPushforwardRestrictionComparison f)).symm

/-- `flatFppfPushforwardRestrictionIso` is the inverse of the canonical
Beck-Chevalley comparison. -/
theorem flatFppfPushforwardRestrictionIso_eq (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P] :
    flatFppfPushforwardRestrictionIso f =
      (asIso (flatFppfPushforwardRestrictionComparison f)).symm :=
  rfl

/-- Direct images around the flat-fppf functoriality square are canonically
isomorphic by composition of cocontinuous pushforwards. -/
def flatFppfFunctorialSquare_homIso (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (flatFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f ⋙ flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(flatFppfTopology Y).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology Y).HasSheafCompose (forget RingCat.{u})] :
    (comp (flatFppfRingedToposHom X) (inheritedFppfRingedToposHom f)).toTopos.pushforward ≅
      (comp (flatFppfMap.ringedToposHom f) (flatFppfRingedToposHom Y)).toTopos.pushforward :=
  sheafPushforwardCocontinuousComp' (flatFppfTopology X) (inheritedFppfTopology X)
      (inheritedFppfTopology Y) (flatFppfInclusion X) (toFunctor f)
      (flatFppfMap_comp_ι f).symm ≪≫
    (sheafPushforwardCocontinuousComp (flatFppfTopology X) (flatFppfTopology Y)
      (inheritedFppfTopology Y) (flatFppfMap f) (flatFppfInclusion Y)).symm

/-- `flatFppfFunctorialSquare_homIso` is the composite of the upper-right
comparison along `(flatFppfMap_comp_ι f).symm` with the inverse of the
composite-pushforward identification of `flatFppfMap f` and
`flatFppfInclusion Y`. -/
theorem flatFppfFunctorialSquare_homIso_eq (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (flatFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f ⋙ flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(flatFppfTopology Y).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology Y).HasSheafCompose (forget RingCat.{u})] :
    flatFppfFunctorialSquare_homIso f =
      sheafPushforwardCocontinuousComp' (flatFppfTopology X)
          (inheritedFppfTopology X) (inheritedFppfTopology Y)
          (flatFppfInclusion X) (toFunctor f) (flatFppfMap_comp_ι f).symm ≪≫
        (sheafPushforwardCocontinuousComp (flatFppfTopology X)
          (flatFppfTopology Y) (inheritedFppfTopology Y) (flatFppfMap f)
          (flatFppfInclusion Y)).symm :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `flatFppfFunctorialSquare_homIso` with ring-valued
direct-image structure maps. -/
theorem flatFppfFunctorialSquare_homIso_comm (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (flatFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f ⋙ flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(flatFppfTopology Y).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology Y).HasSheafCompose (forget RingCat.{u})] :
    (comp (flatFppfRingedToposHom X)
          (inheritedFppfRingedToposHom f)).directStructureMap ≫
        (MorphismOfTopoiIn.ringDirectImageNatTrans
          (flatFppfFunctorialSquare_homIso f).hom).app
          (flatFppfRingedSite X).structureSheaf =
      (comp (flatFppfMap.ringedToposHom f)
        (flatFppfRingedToposHom Y)).directStructureMap := by
  apply ringedSquare_comm_of_underlying
  change _ ≫ (((sheafPushforwardCocontinuousComp' (flatFppfTopology X) (inheritedFppfTopology X) (inheritedFppfTopology Y)
    (flatFppfInclusion X) (toFunctor f) (flatFppfMap_comp_ι f).symm).hom.app
      (RingedSite.Hom.underlyingStructureSheaf (flatFppfRingedSite X))) ≫
    ((sheafPushforwardCocontinuousComp (flatFppfTopology X) (flatFppfTopology Y) (inheritedFppfTopology Y)
      (flatFppfMap f) (flatFppfInclusion Y)).inv.app _)) = _
  erw [← Category.assoc]
  apply (cancel_mono ((sheafPushforwardCocontinuousComp (flatFppfTopology X)
    (flatFppfTopology Y) (inheritedFppfTopology Y) (flatFppfMap f) (flatFppfInclusion Y)).hom.app
      (RingedSite.Hom.underlyingStructureSheaf (flatFppfRingedSite X)))).1
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  apply Sheaf.hom_ext
  simp only [← Category.assoc]
  change (comp (flatFppfRingedToposHom X) (inheritedFppfRingedToposHom f)).underlyingDirectImageMap.hom ≫ _ =
    (comp (flatFppfMap.ringedToposHom f) (flatFppfRingedToposHom Y)).underlyingDirectImageMap.hom ≫ _
  erw [ringedSquare_cocontinuous_comp_directStructureMap_hom, ringedSquare_cocontinuous_comp_directStructureMap_hom]
  erw [sheafPushforwardCocontinuousComp'_homEquiv,
    sheafPushforwardCocontinuousComp_homEquiv]
  congr 1

/-- The commutative square of ringed topoi for a flat morphism of algebraic
stacks, with edges `g'`, `f'`, `f`, and `g`. -/
def flatFppfFunctorialSquare (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (flatFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f ⋙ flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(flatFppfTopology Y).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology Y).HasSheafCompose (forget RingCat.{u})] :
    CommSquare (flatFppfRingedSite X) (ringedSite X)
      (flatFppfRingedSite Y) (ringedSite Y) where
  upper := flatFppfRingedToposHom X
  left := flatFppfMap.ringedToposHom f
  right := inheritedFppfRingedToposHom f
  lower := flatFppfRingedToposHom Y
  cell :=
    { homIso := flatFppfFunctorialSquare_homIso f
      comm := flatFppfFunctorialSquare_homIso_comm f }

/-- The upper edge of `flatFppfFunctorialSquare` is the flat-fppf inclusion of
`X`. -/
theorem flatFppfFunctorialSquare_upper (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (flatFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f ⋙ flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(flatFppfTopology Y).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology Y).HasSheafCompose (forget RingCat.{u})] :
    (flatFppfFunctorialSquare f).upper = flatFppfRingedToposHom X :=
  rfl

/-- The left edge of `flatFppfFunctorialSquare` is the restricted morphism
`f'`. -/
theorem flatFppfFunctorialSquare_left (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (flatFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f ⋙ flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(flatFppfTopology Y).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology Y).HasSheafCompose (forget RingCat.{u})] :
    (flatFppfFunctorialSquare f).left = flatFppfMap.ringedToposHom f :=
  rfl

/-- The right edge of `flatFppfFunctorialSquare` is the inherited-fppf morphism
of `f`. -/
theorem flatFppfFunctorialSquare_right (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (flatFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f ⋙ flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(flatFppfTopology Y).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology Y).HasSheafCompose (forget RingCat.{u})] :
    (flatFppfFunctorialSquare f).right = inheritedFppfRingedToposHom f :=
  rfl

/-- The lower edge of `flatFppfFunctorialSquare` is the flat-fppf inclusion of
`Y`. -/
theorem flatFppfFunctorialSquare_lower (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (flatFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f ⋙ flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(flatFppfTopology Y).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology Y).HasSheafCompose (forget RingCat.{u})] :
    (flatFppfFunctorialSquare f).lower = flatFppfRingedToposHom Y :=
  rfl

/-- The stored `2`-cell of `flatFppfFunctorialSquare` is
`flatFppfFunctorialSquare_homIso`. -/
theorem flatFppfFunctorialSquare_homIso_eq_cell (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (flatFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f ⋙ flatFppfInclusion Y).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(flatFppfTopology Y).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology Y).HasSheafCompose (forget RingCat.{u})] :
    (flatFppfFunctorialSquare f).cell.homIso =
      flatFppfFunctorialSquare_homIso f :=
  rfl

/-- The mixed identity `g'_!(f')⁻¹ ≅ f⁻¹ g_!` of flat-fppf functoriality, as
the left-adjoint mate of `flatFppfPushforwardRestrictionIso`. -/
def flatFppfLowerShriekInverseImageIso (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (inheritedFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasLeftKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasLeftKanExtension P] :
    (flatFppfMap f).sheafPullbackCocontinuous (Type u)
        (flatFppfTopology X) (flatFppfTopology Y) ⋙
      flatFppfLowerShriek X ≅
      flatFppfLowerShriek Y ⋙
        (toFunctor f).sheafPullbackCocontinuous (Type u)
          (inheritedFppfTopology X) (inheritedFppfTopology Y) :=
  Adjunction.leftAdjointUniq
    ((((flatFppfMap f).sheafPullbackCocontinuousAdjunction
            (flatFppfTopology X) (flatFppfTopology Y)).comp
        (flatFppfLowerShriek.adjunction X)).ofNatIsoRight
      (flatFppfPushforwardRestrictionIso f))
    ((flatFppfLowerShriek.adjunction Y).comp
      ((toFunctor f).sheafPullbackCocontinuousAdjunction
        (inheritedFppfTopology X) (inheritedFppfTopology Y)))

/-- `flatFppfLowerShriekInverseImageIso` is the left-adjoint uniqueness
isomorphism of the two adjunctions identified by
`flatFppfPushforwardRestrictionIso`. -/
theorem flatFppfLowerShriekInverseImageIso_eq (f : X ⟶ Y) [Flat f]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfMap f).op.HasPointwiseRightKanExtension P]
    [HasSheafify (inheritedFppfTopology Y) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u, (flatFppfInclusion X).op.HasLeftKanExtension P]
    [∀ P : (flatFppfSite Y)ᵒᵖ ⥤ Type u, (flatFppfInclusion Y).op.HasLeftKanExtension P] :
    flatFppfLowerShriekInverseImageIso f =
      Adjunction.leftAdjointUniq
        ((((flatFppfMap f).sheafPullbackCocontinuousAdjunction
                (flatFppfTopology X) (flatFppfTopology Y)).comp
            (flatFppfLowerShriek.adjunction X)).ofNatIsoRight
          (flatFppfPushforwardRestrictionIso f))
        ((flatFppfLowerShriek.adjunction Y).comp
          ((toFunctor f).sheafPullbackCocontinuousAdjunction
            (inheritedFppfTopology X) (inheritedFppfTopology Y))) :=
  rfl

end AlgebraicGeometry.AlgebraicStack
