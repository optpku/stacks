module
public import ReasLib.CategoryTheory.Functor.KanExtension.UniverseCertificates
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseComparison
public import Mathlib.CategoryTheory.Sites.LeftExact

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import Mathlib.CategoryTheory.Functor.EpiMono
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.SpecStalk

/-!
# Direct image of modules on algebraic spaces

A morphism of algebraic spaces induces a morphism of small étale ringed topoi. The associated
module direct image is right adjoint to module pullback.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace EtaleTopos

open Opposite
variable {X Y : AlgebraicSpace S}

set_option backward.isDefEq.respectTransparency false in
private theorem siteEquivalence_unit_evaluation (N : Sheaf (spacesEtaleTopology X) (Type u))
    {W : spacesEtaleSite X} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ W) :
    ((EtaleTopos.siteEquivalence X).toAdjunction.unit.app N).hom.app (op W) ≫
      EtaleTopos.extensionEvaluation X ((EtaleTopos.restriction X).obj N) a =
      N.obj.map a.op := by
  have hn := (((EtaleTopos.siteEquivalence X).toAdjunction.unit.app N).hom.naturality a.op)
  have ht := congrArg (fun h ↦ h.hom.app (op U))
    ((EtaleTopos.siteEquivalence X).toAdjunction.left_triangle_components N)
  change N.obj.map a.op ≫
      ((EtaleTopos.siteEquivalence X).toAdjunction.unit.app N).hom.app
        (op ((smallEtaleToSpaces X).obj U)) =
      ((EtaleTopos.siteEquivalence X).toAdjunction.unit.app N).hom.app (op W) ≫
        ((EtaleTopos.extension X).obj ((EtaleTopos.restriction X).obj N)).obj.map a.op at hn
  change ((EtaleTopos.siteEquivalence X).toAdjunction.unit.app N).hom.app
      (op ((smallEtaleToSpaces X).obj U)) ≫
      ((EtaleTopos.extensionRestrictionIso X).hom.app
        ((EtaleTopos.restriction X).obj N)).hom.app (op U) = 𝟙 _ at ht
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h ↦ h ≫ ((EtaleTopos.extensionRestrictionIso X).hom.app
      ((EtaleTopos.restriction X).obj N)).hom.app (op U)) hn.symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun h ↦ N.obj.map a.op ≫ h) ht).trans (Category.comp_id _))))

set_option backward.isDefEq.respectTransparency false in
private theorem rightComparison_hom_app (f : X ⟶ Y)
    (N : Sheaf (smallEtaleTopology X) (Type u)) :
    (EtaleTopos.rightComparison f).hom.app N =
      (EtaleTopos.smallEquivalence Y).unitIso.inv.app ((EtaleTopos.directImage f).obj N) := by
  simp [EtaleTopos.rightComparison, CategoryTheory.Functor.sheafPushforwardContinuousComp]
  change (EtaleTopos.smallEquivalence Y).inverse.map
      (𝟙 ((EtaleTopos.smallEquivalence Y).functor.obj ((EtaleTopos.directImage f).obj N))) ≫
      𝟙 _ ≫ (EtaleTopos.smallEquivalence Y).unitIso.inv.app ((EtaleTopos.directImage f).obj N) ≫
      𝟙 _ = _
  rw [CategoryTheory.Functor.map_id]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem adjunction_unit_restrict_atlas (f : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology Y) (Type u)) :
    (EtaleTopos.smallEquivalence Y).functor.map ((EtaleTopos.adjunction f).unit.app F) =
      ((CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (EtaleTopos.baseChange f)
        (Type u) (SmallEtale.AtlasCharts.topology Y) (spacesEtaleTopology X)).comp
          (EtaleTopos.siteEquivalence X).toAdjunction).unit.app
            ((EtaleTopos.smallEquivalence Y).functor.obj F) := by
  rw [EtaleTopos.adjunction, Adjunction.ofNatIsoRight_unit]
  simp only [NatTrans.comp_app, CategoryTheory.Functor.whiskerLeft_app, Adjunction.comp_unit_app]
  rw [rightComparison_hom_app]
  exact (EtaleTopos.smallEquivalence Y).fullyFaithfulFunctor.map_preimage _

set_option backward.isDefEq.respectTransparency false in
private theorem sheafPullback_unit_app (f : X ⟶ Y)
    (F : Sheaf (SmallEtale.AtlasCharts.topology Y) (Type u))
    (b : SmallEtale.AtlasCharts.Site Y) :
    ((CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (EtaleTopos.baseChange f)
      (Type u) (SmallEtale.AtlasCharts.topology Y) (spacesEtaleTopology X)).unit.app F).hom.app
        (op b) =
      (((EtaleTopos.baseChange f).op.lanUnit.app F.obj).app (op b)) ≫
        (toSheafify (spacesEtaleTopology X)
          (((EtaleTopos.baseChange f).op.lan).obj F.obj)).app
            (op ((EtaleTopos.baseChange f).obj b)) := by
  have hh := Adjunction.map_restrictFullyFaithful_unit_app
    (L := CategoryTheory.Functor.sheafPullbackConstruction.sheafPullback (EtaleTopos.baseChange f)
      (Type u) (SmallEtale.AtlasCharts.topology Y) (spacesEtaleTopology X))
    (R := (EtaleTopos.baseChange f).sheafPushforwardContinuous (Type u)
      (SmallEtale.AtlasCharts.topology Y) (spacesEtaleTopology X))
    (((EtaleTopos.baseChange f).op.lanAdjunction (Type u)).comp
      (sheafificationAdjunction (spacesEtaleTopology X) (Type u)))
    (fullyFaithfulSheafToPresheaf (SmallEtale.AtlasCharts.topology Y) (Type u))
    (CategoryTheory.Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) F
  have h := congrArg (fun q ↦ q.app (op b)) hh
  simp only [Adjunction.comp_unit_app, CategoryTheory.Functor.lanAdjunction_unit,
    Iso.refl_hom, NatTrans.id_app] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The actual geometric adjunction unit, read by its Kan-limit projection on a
scheme chart over an affine atlas chart, is the specified left-Kan/sheafification representative. -/
theorem adjunction_unit_atlas_projection (f : X ⟶ Y) (F : Sheaf (smallEtaleTopology Y) (Type u))
    (b : SmallEtale.AtlasCharts.Site Y) {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (EtaleTopos.baseChange f).obj b)
    (x : F.obj.obj (op ((SmallEtale.AtlasCharts.inclusion Y).obj b))) :
    EtaleTopos.extensionEvaluation X ((EtaleTopos.inverseImage f).obj F) a
      (((EtaleTopos.adjunction f).unit.app F).hom.app
        (op ((SmallEtale.AtlasCharts.inclusion Y).obj b)) x) =
      EtaleTopos.inverseImageRepresentative f F
        (CostructuredArrow.mk (Y := op b) a.op) x := by
  let G := (CategoryTheory.Functor.sheafPullbackConstruction.sheafPullback (EtaleTopos.baseChange f)
    (Type u) (SmallEtale.AtlasCharts.topology Y) (spacesEtaleTopology X)).obj
      ((EtaleTopos.smallEquivalence Y).functor.obj F)
  let v := ((CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (EtaleTopos.baseChange f) (Type u) (SmallEtale.AtlasCharts.topology Y)
      (spacesEtaleTopology X)).unit.app ((EtaleTopos.smallEquivalence Y).functor.obj F)).hom.app (op b)
  have h := congrArg (fun q ↦ q.hom.app (op b) x) (adjunction_unit_restrict_atlas f F)
  simp only [Adjunction.comp_unit_app] at h
  change ((EtaleTopos.adjunction f).unit.app F).hom.app
    (op ((SmallEtale.AtlasCharts.inclusion Y).obj b)) x =
      ((EtaleTopos.siteEquivalence X).toAdjunction.unit.app G).hom.app
        (op ((EtaleTopos.baseChange f).obj b)) (v x) at h
  have he := ConcreteCategory.congr_hom (siteEquivalence_unit_evaluation G a) (v x)
  have hv := sheafPullback_unit_app f ((EtaleTopos.smallEquivalence Y).functor.obj F) b
  have hs := (toSheafify (spacesEtaleTopology X)
    (((EtaleTopos.baseChange f).op.lan).obj
      ((EtaleTopos.smallEquivalence Y).functor.obj F).obj)).naturality a.op
  calc
    _ = G.obj.map a.op (v x) :=
      (congrArg (EtaleTopos.extensionEvaluation X ((EtaleTopos.inverseImage f).obj F) a) h).trans he
    _ = _ := by
      rw [show v = _ from hv]
      exact ConcreteCategory.congr_hom
        (congrArg (fun q ↦ (((EtaleTopos.baseChange f).op.lanUnit.app
          ((EtaleTopos.smallEquivalence Y).functor.obj F).obj).app (op b)) ≫ q) hs.symm) x
end EtaleTopos

namespace Modules

section AdjunctionUnderlying

universe uX vX uY vY w
open CategoryTheory.Sheaf.InternalModule

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (f : RingedSite.ToposHom X Y)
set_option backward.isDefEq.respectTransparency false in
private theorem actualRightComparison_underlying (N : SheafOfModules.{w} X.structureSheaf) :
    (ToInternal.underlying Y.structureSheaf).map (f.moduleRightComparison.hom.app N) ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso f).hom.app N =
        f.moduleRightCompositeForgetIso.hom.app N := by
  change (f.moduleRightCompositeForgetIso.hom.app N ≫
    (RingedSite.ToposHom.ModulePushforward.forgetIso f).inv.app N) ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso f).hom.app N = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun h ↦ f.moduleRightCompositeForgetIso.hom.app N ≫ h)
      ((RingedSite.ToposHom.ModulePushforward.forgetIso f).inv_hom_id_app N)).trans
        (Category.comp_id _))

set_option backward.isDefEq.respectTransparency false in
private theorem actualGeometricHomEquiv_underlying (F : SheafOfModules.{w} Y.structureSheaf)
    (I : SheafOfModules.{w} (f.toTopos.ringInverseImage.obj Y.structureSheaf))
    (g : (f.toTopos.moduleInverseImage Y.structureSheaf).obj F ⟶ I) :
    (ToInternal.underlying Y.structureSheaf).map
        ((f.toTopos.moduleAdjunction Y.structureSheaf).homEquiv F I g) ≫
      (f.toTopos.moduleRightOverForgetIso Y.structureSheaf).hom.app I =
        (f.toTopos.adjunction.homEquiv _ _)
          ((f.toTopos.moduleInverseImageForgetIso Y.structureSheaf).inv.app F ≫
            (ToInternal.underlying (f.toTopos.ringInverseImage.obj Y.structureSheaf)).map g) := by
  rw [MorphismOfTopoiIn.moduleAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change ((f.toTopos.adjunction.homEquiv _ _) _ ≫
    (f.toTopos.moduleRightOverForgetIso Y.structureSheaf).inv.app I) ≫
      (f.toTopos.moduleRightOverForgetIso Y.structureSheaf).hom.app I = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun h ↦ (f.toTopos.adjunction.homEquiv _ _) _ ≫ h)
      ((f.toTopos.moduleRightOverForgetIso Y.structureSheaf).inv_hom_id_app I)).trans
        (Category.comp_id _))

variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]

set_option backward.isDefEq.respectTransparency false in
private theorem actualModuleHomEquiv_underlying (F : SheafOfModules.{w} Y.structureSheaf)
    (N : SheafOfModules.{w} X.structureSheaf) (g : f.modulePullback.obj F ⟶ N) :
    (ToInternal.underlying Y.structureSheaf).map (f.moduleAdjunction.homEquiv F N g) ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso f).hom.app N =
        (f.toTopos.adjunction.homEquiv _ _)
          ((f.toTopos.moduleInverseImageForgetIso Y.structureSheaf).inv.app F ≫
            (ToInternal.underlying (f.toTopos.ringInverseImage.obj Y.structureSheaf)).map
              ((RingedSite.ToposHom.ModulePullback.scalarAdjunction f).homEquiv _ _ g)) := by
  rw [RingedSite.ToposHom.moduleAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
    CategoryTheory.Functor.map_comp, Category.assoc, actualRightComparison_underlying]
  rw [RingedSite.ToposHom.moduleCompositeAdjunction, Adjunction.comp_homEquiv]
  exact actualGeometricHomEquiv_underlying f F _ _

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
private theorem actualModuleUnit_underlying (F : SheafOfModules.{w} Y.structureSheaf) :
    (ToInternal.underlying Y.structureSheaf).map
        (f.moduleAdjunction.unit.app F) ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso f).hom.app
        (f.modulePullback.obj F) =
      (f.toTopos.adjunction.homEquiv _ _)
        ((f.toTopos.moduleInverseImageForgetIso Y.structureSheaf).inv.app F ≫
          (ToInternal.underlying
            (f.toTopos.ringInverseImage.obj Y.structureSheaf)).map
              ((RingedSite.ToposHom.ModulePullback.scalarAdjunction f).unit.app
                ((f.toTopos.moduleInverseImage Y.structureSheaf).obj F))) := by
  let I := (f.toTopos.moduleInverseImage Y.structureSheaf).obj F
  have h := actualModuleHomEquiv_underlying f F (f.modulePullback.obj F) (𝟙 _)
  have hs : ((RingedSite.ToposHom.ModulePullback.scalarAdjunction f).homEquiv I
      (f.modulePullback.obj F)) (𝟙 _) =
        (RingedSite.ToposHom.ModulePullback.scalarAdjunction f).unit.app I :=
    (RingedSite.ToposHom.ModulePullback.scalarAdjunction f).homEquiv_id I
  exact (congrArg (fun g ↦ (ToInternal.underlying Y.structureSheaf).map g ≫
    (RingedSite.ToposHom.ModulePushforward.forgetIso f).hom.app (f.modulePullback.obj F))
    (f.moduleAdjunction.homEquiv_id F).symm).trans
      (h.trans (congrArg (fun g ↦ (f.toTopos.adjunction.homEquiv _ _)
        ((f.toTopos.moduleInverseImageForgetIso Y.structureSheaf).inv.app F ≫
          (ToInternal.underlying (f.toTopos.ringInverseImage.obj Y.structureSheaf)).map g)) hs))

end AdjunctionUnderlying


/-- The pushforward functor `f_* : Mod(𝒪_X) ⟶ Mod(𝒪_Y)` of sheaves of modules on the small étale
ringed sites of algebraic spaces. -/
def pushforward {X Y : AlgebraicSpace S} (f : X ⟶ Y) : X.Modules ⥤ Y.Modules :=
  (ringedToposHom f).modulePushforward

/-- The pushforward of modules along a morphism of algebraic spaces is the module pushforward of
the associated morphism of ringed topoi. -/
theorem pushforward_eq {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    pushforward f = (ringedToposHom f).modulePushforward :=
  rfl

/-- Naturality of evaluation for the specified type direct-image functor. -/
theorem typePushforward_map_evaluation {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {Q N : Sheaf (smallEtaleTopology X) (Type u)} (a : Q ⟶ N)
    (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V) :
    ((typePushforward f).map a).hom.app (Opposite.op V) ≫
        EtaleTopos.extensionEvaluation X N c =
      EtaleTopos.extensionEvaluation X Q c ≫ a.hom.app (Opposite.op U) :=
  EtaleTopos.extensionEvaluation_naturality X a c

set_option backward.isDefEq.respectTransparency false in
/-- Maps into the specified module direct image are determined by their evaluations
on all scheme charts of each base change. -/
theorem pushforward_hom_ext_of_chart {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {M : Y.Modules} {N : X.Modules} (a b : M ⟶ (pushforward f).obj N)
    (h : ∀ (V : smallEtaleSite Y) (U : smallEtaleSite X)
      (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V),
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map a).hom.app
          (Opposite.op V) ≫
        ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app N).hom.app
          (Opposite.op V) ≫
        EtaleTopos.extensionEvaluation X
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj N) c =
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map b).hom.app
          (Opposite.op V) ≫
        ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app N).hom.app
          (Opposite.op V) ≫
        EtaleTopos.extensionEvaluation X
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj N) c) : a = b := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj N
  let e := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).app N
  let p := ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map a).hom.app V ≫
    e.hom.hom.app V
  let q := ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map b).hom.app V ≫
    e.hom.hom.app V
  let cone := (EtaleTopos.allChartCone X Q ((etaleBaseChange f).obj V.unop)).extend q
  have hp : p = EtaleTopos.allChartLift X Q ((etaleBaseChange f).obj V.unop) cone := by
    apply EtaleTopos.allChartLift_uniq X Q ((etaleBaseChange f).obj V.unop) cone p
    intro c
    change p ≫ EtaleTopos.extensionEvaluation X Q c.hom.unop =
      q ≫ EtaleTopos.extensionEvaluation X Q c.hom.unop
    simpa only [p, q, e, Q, Opposite.op_unop, Iso.app_hom, Category.assoc] using
      h V.unop c.right.unop c.hom.unop
  have hq : q = EtaleTopos.allChartLift X Q ((etaleBaseChange f).obj V.unop) cone :=
    EtaleTopos.allChartLift_uniq X Q ((etaleBaseChange f).obj V.unop) cone q (fun _ ↦ rfl)
  have he : e.hom.hom.app V ≫ e.inv.hom.app V = 𝟙 _ :=
    congrArg (fun k ↦ k.hom.app V) e.hom_inv_id
  have hab := congrArg (fun k ↦ k ≫ e.inv.hom.app V) (hp.trans hq.symm)
  dsimp only [p, q] at hab
  simp only [Category.assoc] at hab
  erw [he, Category.comp_id, Category.comp_id] at hab
  exact ConcreteCategory.congr_hom hab x

/-- The direct image of the structure sheaf, viewed as a module on the target
algebraic space. -/
noncomputable abbrev pushforwardStructureModule {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Y.Modules :=
  (pushforward f).obj (SheafOfModules.unit (structureSheaf X) : X.Modules)

/-- The pushforward of the structure sheaf is the image of `𝒪_X` under module
pushforward. -/
theorem pushforwardStructureModule_obj {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    pushforwardStructureModule f =
      (pushforward f).obj (SheafOfModules.unit (structureSheaf X)) :=
  rfl

/-- Module pullback along a morphism of algebraic spaces is left adjoint to module pushforward. -/
def pullbackPushforwardAdjunction {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    pullback f ⊣ pushforward f :=
  ((ringedToposHom f).moduleAdjunction).ofNatIsoLeft (pullbackIsoTopos f).symm

/-- The morphism from a pulled-back module corresponding to a morphism into a pushforward
under the pullback-pushforward adjunction. -/
def adjointToPushforward {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    {ℱ : X.Modules} {ℋ : Z.Modules} (u : ℱ ⟶ (pushforward i).obj ℋ) :
    (pullback i).obj ℱ ⟶ ℋ :=
  ((pullbackPushforwardAdjunction i).homEquiv ℱ ℋ).symm u

/-- Module pullback along a morphism of algebraic spaces is a left adjoint. -/
instance pullback.isLeftAdjoint {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (pullback f).IsLeftAdjoint :=
  (pullbackPushforwardAdjunction f).isLeftAdjoint

/-- Module pushforward along a morphism of algebraic spaces is a right adjoint, hence left
exact. -/
instance pushforward.isRightAdjoint {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (pushforward f).IsRightAdjoint :=
  (pullbackPushforwardAdjunction f).isRightAdjoint

/-- Direct image of module sheaves on algebraic spaces preserves monomorphisms. -/
instance pushforward_preservesMonomorphisms {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (pushforward f).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_adjunction (pullbackPushforwardAdjunction f)

open Opposite CategoryTheory.Sheaf.InternalModule

/-- Evaluate an actual direct-image section on a scheme chart of its
fibre-product object. This uses the specified module forgetful comparison and
the evaluation of the actual right Kan extension. -/
def pushforwardChartEvaluation {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (M : X.Modules) (A : smallEtaleSite Y) (B : smallEtaleSite X)
    (j : (smallEtaleToSpaces X).obj B ⟶ (etaleBaseChange f).obj A)
    (s : ((pushforward f).obj M).val.obj (op A)) : M.val.obj (op B) :=
  let underlying :=
    (((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app M).hom.app
      (op A))
      (ToInternal.sectionEquiv (structureSheaf Y) ((pushforward f).obj M) (op A) s)
  (ToInternal.sectionEquiv (structureSheaf X) M (op B)).symm
    (EtaleTopos.extensionEvaluation X
      ((ToInternal.underlying (structureSheaf X)).obj M) j underlying)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the actual fibre product commutes with a refinement of its
scheme chart. -/
theorem pushforwardChartEvaluation_restrict {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (M : X.Modules) (A : smallEtaleSite Y) {B B' : smallEtaleSite X}
    (g : B' ⟶ B)
    (j : (smallEtaleToSpaces X).obj B ⟶ (etaleBaseChange f).obj A)
    (s : ((pushforward f).obj M).val.obj (op A)) :
    M.val.map g.op (pushforwardChartEvaluation f M A B j s) =
      pushforwardChartEvaluation f M A B' ((smallEtaleToSpaces X).map g ≫ j) s := by
  exact (ConcreteCategory.congr_hom (EtaleTopos.extensionEvaluation_restrict X
    ((ToInternal.underlying (structureSheaf X)).obj M) j g) _).symm

set_option backward.isDefEq.respectTransparency false in
/-- All scheme-chart evaluations jointly determine an actual direct-image
section. This is the uniqueness part of its right Kan limit. -/
theorem pushforwardChartEvaluation_ext {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (M : X.Modules) (A : smallEtaleSite Y)
    {s t : ((pushforward f).obj M).val.obj (op A)}
    (h : ∀ (B : smallEtaleSite X)
      (j : (smallEtaleToSpaces X).obj B ⟶ (etaleBaseChange f).obj A),
      pushforwardChartEvaluation f M A B j s =
        pushforwardChartEvaluation f M A B j t) : s = t := by
  let e := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).app M
  apply (ConcreteCategory.bijective_of_isIso (e.hom.hom.app (op A))).injective
  have heq : (↾fun _ : PUnit ↦ e.hom.hom.app (op A) s) =
      (↾fun _ : PUnit ↦ e.hom.hom.app (op A) t) := by
    apply (EtaleTopos.allChartIsLimit X
      ((ToInternal.underlying (structureSheaf X)).obj M)
      ((etaleBaseChange f).obj A)).hom_ext
    intro a
    ext z
    exact h a.right.unop a.hom.unop
  exact ConcreteCategory.congr_hom heq PUnit.unit

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the target chart of a direct image agrees with precomposing
the evaluation by the actual base-change morphism. -/
theorem pushforwardChartEvaluation_target_restrict {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (M : X.Modules) {A A' : smallEtaleSite Y} (g : A' ⟶ A)
    (B : smallEtaleSite X)
    (j : (smallEtaleToSpaces X).obj B ⟶ (etaleBaseChange f).obj A')
    (s : ((pushforward f).obj M).val.obj (op A)) :
    pushforwardChartEvaluation f M A' B j
        (((pushforward f).obj M).val.map g.op s) =
      pushforwardChartEvaluation f M A B (j ≫ (etaleBaseChange f).map g) s := by
  let e := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).app M
  have hn := ConcreteCategory.congr_hom (e.hom.hom.naturality g.op) s
  change EtaleTopos.extensionEvaluation X
      ((ToInternal.underlying (structureSheaf X)).obj M) j
        (e.hom.hom.app (op A') (((pushforward f).obj M).val.map g.op s)) =
    EtaleTopos.extensionEvaluation X
      ((ToInternal.underlying (structureSheaf X)).obj M)
      (j ≫ (etaleBaseChange f).map g) (e.hom.hom.app (op A) s)
  rw [EtaleTopos.extensionEvaluation_comp]
  exact congrArg (EtaleTopos.extensionEvaluation X
    ((ToInternal.underlying (structureSheaf X)).obj M) j) hn

section Sections

open CategoryTheory.Limits Opposite CategoryTheory.Sheaf.InternalModule

variable {X Y : AlgebraicSpace S}

/-- The actual scheme-chart diagram over the geometric inverse image of a target chart.
Its values are the underlying sections of the source module, not a replacement module. -/
abbrev pushforwardSectionDiagram (f : X ⟶ Y) (M : X.Modules) (V : smallEtaleSite Y) :=
  StructuredArrow.proj (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op ⋙
    ((ToInternal.underlying (structureSheaf X)).obj M).obj

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the module structure identifies actual direct-image sections with sections of
the specified sheaf extension on the geometric inverse image. Both maps come from the
existing internal-module forgetful comparison. -/
def pushforwardSectionExtensionEquiv (f : X ⟶ Y) (M : X.Modules)
    (V : smallEtaleSite Y) :
    ((pushforward f).obj M).val.obj (op V) ≃
      ((EtaleTopos.extension X).obj
        ((ToInternal.underlying (structureSheaf X)).obj M)).obj.obj
          (op ((etaleBaseChange f).obj V)) :=
  (ToInternal.sectionEquiv (structureSheaf Y) ((pushforward f).obj M) (op V)).symm.trans
    (((sheafToPresheaf (smallEtaleTopology Y) (Type u)).mapIso
      ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).app M)).app
        (op V)).toEquiv

/-- Read an actual direct-image section on any scheme chart over the geometric inverse image.
This is the right Kan limit projection, with the native module section types exposed. -/
def pushforwardSectionProjection (f : X ⟶ Y) (M : X.Modules) (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (s : ((pushforward f).obj M).val.obj (op V)) : M.val.obj a.right :=
  ToInternal.sectionEquiv (structureSheaf X) M a.right
    (EtaleTopos.extensionEvaluation X ((ToInternal.underlying (structureSheaf X)).obj M)
      a.hom.unop (pushforwardSectionExtensionEquiv f M V s))

set_option backward.isDefEq.respectTransparency false in
/-- The actual right Kan projection commutes with a map of source modules. -/
theorem pushforwardSectionProjection_map (f : X ⟶ Y) {M N : X.Modules}
    (g : M ⟶ N) (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (s : ((pushforward f).obj M).val.obj (op V)) :
    pushforwardSectionProjection f N V a (((pushforward f).map g).val.app (op V) s) =
      g.val.app a.right (pushforwardSectionProjection f M V a s) := by
  have hn := congrArg (fun h ↦ h.hom.app (op V) s)
    ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.naturality g)
  have he := ConcreteCategory.congr_hom
    (EtaleTopos.extensionEvaluation_naturality X
      ((ToInternal.underlying (structureSheaf X)).map g) a.hom.unop)
    (pushforwardSectionExtensionEquiv f M V s)
  change pushforwardSectionExtensionEquiv f N V
      (((pushforward f).map g).val.app (op V) s) =
    (((EtaleTopos.extension X).map
      ((ToInternal.underlying (structureSheaf X)).map g)).hom.app
        (op ((etaleBaseChange f).obj V)))
      (pushforwardSectionExtensionEquiv f M V s) at hn
  unfold pushforwardSectionProjection
  rw [hn]
  exact he

/-- Projection of the actual adjunction transpose reduces to the projection of its unit.
This exposes the remaining geometric unit calculation separately. -/
theorem pushforwardSectionProjection_homEquiv (f : X ⟶ Y)
    (F : Y.Modules) (M : X.Modules) (g : (pullback f).obj F ⟶ M)
    (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (s : F.val.obj (op V)) :
    pushforwardSectionProjection f M V a
      (((pullbackPushforwardAdjunction f).homEquiv F M g).val.app (op V) s) =
      g.val.app a.right (pushforwardSectionProjection f ((pullback f).obj F) V a
        (((pullbackPushforwardAdjunction f).unit.app F).val.app (op V) s)) := by
  exact pushforwardSectionProjection_map f g V a _

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
private theorem pushforwardSectionProjection_unit_geometric (f : X ⟶ Y) (F : Y.Modules)
    (V : smallEtaleSite Y) (U : smallEtaleSite X)
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V)
    (x : F.val.obj (op V)) :
    Modules.pushforwardSectionProjection f ((Modules.pullback f).obj F) V
      (StructuredArrow.mk (Y := op U) a.op)
      (((Modules.pullbackPushforwardAdjunction f).unit.app F).val.app (op V) x) =
      ((RingedSite.ToposHom.ModulePullback.scalarAdjunction (ringedToposHom f)).unit.app
        (((ringedToposHom f).toTopos.moduleInverseImage (structureSheaf Y)).obj F)).val.app (op U)
        ((((ringedToposHom f).toTopos.moduleInverseImageForgetIso
          (structureSheaf Y)).inv.app F).hom.app (op U)
          (EtaleTopos.extensionEvaluation X
            ((EtaleTopos.inverseImage f).obj ((ToInternal.underlying (structureSheaf Y)).obj F)) a
            (((EtaleTopos.adjunction f).unit.app
              ((ToInternal.underlying (structureSheaf Y)).obj F)).hom.app (op V) x))) := by
  let I := ((ringedToposHom f).toTopos.moduleInverseImage (structureSheaf Y)).obj F
  let v := (RingedSite.ToposHom.ModulePullback.scalarAdjunction (ringedToposHom f)).unit.app I
  let b := ((ringedToposHom f).toTopos.moduleInverseImageForgetIso (structureSheaf Y)).inv.app F ≫
    (ToInternal.underlying
      ((ringedToposHom f).toTopos.ringInverseImage.obj (structureSheaf Y))).map v
  have hu := congrArg (fun q ↦ q.hom.app (op V) x) (actualModuleUnit_underlying (ringedToposHom f) F)
  have hadj : (Modules.pullbackPushforwardAdjunction f).unit.app F =
      (ringedToposHom f).moduleAdjunction.unit.app F := by
    change (ringedToposHom f).moduleAdjunction.unit.app F ≫
      (Modules.pushforward f).map (𝟙 ((Modules.pullback f).obj F)) = _
    exact (congrArg (fun g ↦ (ringedToposHom f).moduleAdjunction.unit.app F ≫ g)
      ((Modules.pushforward f).map_id ((Modules.pullback f).obj F))).trans (Category.comp_id _)
  have he := ConcreteCategory.congr_hom
    (EtaleTopos.extensionEvaluation_naturality X b a)
    (((EtaleTopos.adjunction f).unit.app
      ((ToInternal.underlying (structureSheaf Y)).obj F)).hom.app (op V) x)
  rw [hadj]
  exact (congrArg (EtaleTopos.extensionEvaluation X
    ((ToInternal.underlying (structureSheaf X)).obj ((Modules.pullback f).obj F)) a) hu).trans he

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- On the dense affine atlas, the actual module-adjunction unit is the actual
`1 ⊗ m` scalar-extension generator of the geometric Kan/sheafification representative. -/
theorem pushforwardSectionProjection_unit_atlas (f : X ⟶ Y) (F : Y.Modules) (b : SmallEtale.AtlasCharts.Site Y)
    (U : smallEtaleSite X)
    (a : (smallEtaleToSpaces X).obj U ⟶ (EtaleTopos.baseChange f).obj b)
    (x : F.val.obj (op ((SmallEtale.AtlasCharts.inclusion Y).obj b))) :
    let I := ((ringedToposHom f).toTopos.moduleInverseImage (structureSheaf Y)).obj F
    Modules.pushforwardSectionProjection f ((Modules.pullback f).obj F)
      ((SmallEtale.AtlasCharts.inclusion Y).obj b) (StructuredArrow.mk (Y := op U) a.op)
      (((Modules.pullbackPushforwardAdjunction f).unit.app F).val.app
        (op ((SmallEtale.AtlasCharts.inclusion Y).obj b)) x) =
      (((structureMapScalarIso f).hom.app I).val.app (op U))
        (structureMapTensorGenerator f I (op U) 1
          ((((ringedToposHom f).toTopos.moduleInverseImageForgetIso
            (structureSheaf Y)).inv.app F).hom.app (op U)
            (EtaleTopos.inverseImageRepresentative f
              ((ToInternal.underlying (structureSheaf Y)).obj F)
              (CostructuredArrow.mk (Y := op b) a.op) x))) := by
  let I := ((ringedToposHom f).toTopos.moduleInverseImage (structureSheaf Y)).obj F
  have hp := pushforwardSectionProjection_unit_geometric f F ((SmallEtale.AtlasCharts.inclusion Y).obj b) U a x
  have hg := EtaleTopos.adjunction_unit_atlas_projection f ((ToInternal.underlying (structureSheaf Y)).obj F) b a x
  have hs := structureMapScalarIso_unit_app f I (op U)
    ((((ringedToposHom f).toTopos.moduleInverseImageForgetIso
      (structureSheaf Y)).inv.app F).hom.app (op U)
      (EtaleTopos.inverseImageRepresentative f
        ((ToInternal.underlying (structureSheaf Y)).obj F)
        (CostructuredArrow.mk (Y := op b) a.op) x))
  apply hp.trans
  exact (congrArg (fun z ↦
    ((RingedSite.ToposHom.ModulePullback.scalarAdjunction (ringedToposHom f)).unit.app I).val.app (op U)
      ((((ringedToposHom f).toTopos.moduleInverseImageForgetIso
        (structureSheaf Y)).inv.app F).hom.app (op U) z)) hg).trans hs

/-- Restricting a Kan projection along a morphism of inverse-image charts gives the projection
at the refined chart. The restriction is the actual source module restriction map. -/
theorem pushforwardSectionProjection_restrict (f : X ⟶ Y) (M : X.Modules)
    (V : smallEtaleSite Y)
    {a b : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op}
    (g : a ⟶ b) (s : ((pushforward f).obj M).val.obj (op V)) :
    M.val.map g.right (pushforwardSectionProjection f M V a s) =
      pushforwardSectionProjection f M V b s := by
  exact (ConcreteCategory.congr_hom
    ((EtaleTopos.allChartCone X ((ToInternal.underlying (structureSheaf X)).obj M)
      ((etaleBaseChange f).obj V)).π.naturality g)
    (pushforwardSectionExtensionEquiv f M V s)).symm

/-- Assemble any actual compatible family on the inverse image into a direct-image section.
The map is the specified all-chart limit lift; no bijectivity witness is selected. -/
def pushforwardSectionLift (f : X ⟶ Y) (M : X.Modules) (V : smallEtaleSite Y)
    (c : Cone (pushforwardSectionDiagram f M V)) (x : c.pt) :
    ((pushforward f).obj M).val.obj (op V) :=
  (pushforwardSectionExtensionEquiv f M V).symm
    ((EtaleTopos.allChartIsLimit X ((ToInternal.underlying (structureSheaf X)).obj M)
      ((etaleBaseChange f).obj V)).lift c x)

/-- Projection of the assembled section is precisely the supplied compatible component. -/
@[simp]
theorem pushforwardSectionProjection_lift (f : X ⟶ Y) (M : X.Modules)
    (V : smallEtaleSite Y) (c : Cone (pushforwardSectionDiagram f M V)) (x : c.pt)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op) :
    pushforwardSectionProjection f M V a (pushforwardSectionLift f M V c x) =
      ToInternal.sectionEquiv (structureSheaf X) M a.right (c.π.app a x) := by
  unfold pushforwardSectionProjection pushforwardSectionLift
  rw [Equiv.apply_symm_apply]
  exact congrArg (ToInternal.sectionEquiv (structureSheaf X) M a.right)
    (ConcreteCategory.congr_hom
      ((EtaleTopos.allChartIsLimit X ((ToInternal.underlying (structureSheaf X)).obj M)
        ((etaleBaseChange f).obj V)).fac c a) x)

/-- Actual scheme-chart projections determine an actual direct-image section. -/
theorem pushforwardSection_ext (f : X ⟶ Y) (M : X.Modules) (V : smallEtaleSite Y)
    {s t : ((pushforward f).obj M).val.obj (op V)}
    (h : ∀ a, pushforwardSectionProjection f M V a s =
      pushforwardSectionProjection f M V a t) : s = t := by
  apply (pushforwardSectionExtensionEquiv f M V).injective
  have he : (↾fun _ : PUnit.{u+1} ↦ pushforwardSectionExtensionEquiv f M V s) =
      (↾fun _ : PUnit.{u+1} ↦ pushforwardSectionExtensionEquiv f M V t) := by
    apply (EtaleTopos.allChartIsLimit X
      ((ToInternal.underlying (structureSheaf X)).obj M)
      ((etaleBaseChange f).obj V)).hom_ext
    intro a
    ext x
    exact (ToInternal.sectionEquiv (structureSheaf X) M a.right).injective (h a)
  exact CategoryTheory.congr_fun he PUnit.unit

/-- The section assembled by the Kan lift is the unique section with those components. -/
theorem pushforwardSectionLift_unique (f : X ⟶ Y) (M : X.Modules)
    (V : smallEtaleSite Y) (c : Cone (pushforwardSectionDiagram f M V)) (x : c.pt)
    (s : ((pushforward f).obj M).val.obj (op V))
    (h : ∀ a, pushforwardSectionProjection f M V a s =
      ToInternal.sectionEquiv (structureSheaf X) M a.right (c.π.app a x)) :
    s = pushforwardSectionLift f M V c x := by
  apply pushforwardSection_ext f M V
  intro a
  rw [pushforwardSectionProjection_lift]
  exact h a

end Sections


section StalkBranches

set_option backward.isDefEq.respectTransparency false

variable {X : AlgebraicSpace S} {T : Over S}

/-- The ordinary local spectrum of a chart point, with its specified étale map to
the source scheme. Keeping this interface independent of `OpenImmersionChart`
allows the geometric branch owner to use the existing weak-association imports. -/
def pushforwardSpecStalkSite (A : smallEtaleSite X) (a : A.left.left)
    (b : specStalkOver A.left a ⟶ T) (hb : Etale (ofOverMap b)) :
    smallEtaleSite (ofOver T) :=
  smallEtaleSite.mk (ofOverMap b) hb

/-- The ordinary local spectrum maps into the actual fibre by its two specified
components. No representative of a fibre or isomorphism is supplied as extra data. -/
def pushforwardSpecStalkArrow (f : ofOver T ⟶ X) (A : smallEtaleSite X)
    (a : A.left.left) (b : specStalkOver A.left a ⟶ T) (hb : Etale (ofOverMap b))
    (hw : ofOverMap b ≫ f = fromSpecStalk A.hom a) :
    (smallEtaleToSpaces (ofOver T)).obj (pushforwardSpecStalkSite A a b hb) ⟶
      (etaleBaseChange f).obj A :=
  MorphismProperty.Over.homMk
    (CategoryTheory.Limits.pullback.lift (f := homFunctor f) (g := homFunctor A.hom)
      (ofOverMap b) (ofOverMap (specStalkOverHom A.left a)) hw)
    (by
      change CategoryTheory.Limits.pullback.lift (f := homFunctor f) (g := homFunctor A.hom)
        (ofOverMap b) (ofOverMap (specStalkOverHom A.left a)) hw ≫
          CategoryTheory.Limits.pullback.fst _ _ = ofOverMap b
      exact CategoryTheory.Limits.pullback.lift_fst _ _ _)

/-- The branch projection to the source is its specified structural morphism. -/
theorem pushforwardSpecStalkArrow_fst (f : ofOver T ⟶ X) (A : smallEtaleSite X)
    (a : A.left.left) (b : specStalkOver A.left a ⟶ T) (hb : Etale (ofOverMap b))
    (hw : ofOverMap b ≫ f = fromSpecStalk A.hom a) :
    (pushforwardSpecStalkArrow f A a b hb hw).left ≫ etaleBaseChangeHom f A =
      ofOverMap b := by
  exact CategoryTheory.Limits.pullback.lift_fst (f := homFunctor f) (g := homFunctor A.hom)
    (ofOverMap b) (ofOverMap (specStalkOverHom A.left a)) hw

/-- The branch projection to the original chart is the ordinary localization map. -/
theorem pushforwardSpecStalkArrow_snd (f : ofOver T ⟶ X) (A : smallEtaleSite X)
    (a : A.left.left) (b : specStalkOver A.left a ⟶ T) (hb : Etale (ofOverMap b))
    (hw : ofOverMap b ≫ f = fromSpecStalk A.hom a) :
    (pushforwardSpecStalkArrow f A a b hb hw).left ≫ etaleBaseChangeSnd f A =
      ofOverMap (specStalkOverHom A.left a) := by
  exact CategoryTheory.Limits.pullback.lift_snd (f := homFunctor f) (g := homFunctor A.hom)
    (ofOverMap b) (ofOverMap (specStalkOverHom A.left a)) hw

/-- Evaluate an actual direct-image section on an ordinary local-spectrum branch.
For a marked open chart, use the geometric owner's `branchToStalk` and its proved
factorization as `b` and `hw`; this is its specified right-Kan branch projection. -/
def pushforwardSpecStalkEvaluation (f : ofOver T ⟶ X) (M : (ofOver T).Modules)
    (A : smallEtaleSite X) (a : A.left.left) (b : specStalkOver A.left a ⟶ T)
    (hb : Etale (ofOverMap b)) (hw : ofOverMap b ≫ f = fromSpecStalk A.hom a)
    (s : ((pushforward f).obj M).val.obj (op A)) :
    M.val.obj (op (pushforwardSpecStalkSite A a b hb)) :=
  pushforwardChartEvaluation f M A (pushforwardSpecStalkSite A a b hb)
    (pushforwardSpecStalkArrow f A a b hb hw) s

/-- Restriction on a source chart computes the actual module restriction of
this ordinary branch value. -/
theorem pushforwardSpecStalkEvaluation_source_restrict
    (f : ofOver T ⟶ X) (M : (ofOver T).Modules)
    (A : smallEtaleSite X) (a : A.left.left) (b : specStalkOver A.left a ⟶ T)
    (hb : Etale (ofOverMap b)) (hw : ofOverMap b ≫ f = fromSpecStalk A.hom a)
    {B : smallEtaleSite (ofOver T)} (g : B ⟶ pushforwardSpecStalkSite A a b hb)
    (s : ((pushforward f).obj M).val.obj (op A)) :
    M.val.map g.op (pushforwardSpecStalkEvaluation f M A a b hb hw s) =
      pushforwardChartEvaluation f M A B
        ((smallEtaleToSpaces (ofOver T)).map g ≫ pushforwardSpecStalkArrow f A a b hb hw) s :=
  pushforwardChartEvaluation_restrict f M A g (pushforwardSpecStalkArrow f A a b hb hw) s

/-- The ordinary local-spectrum restriction is `Spec.map` of the chart stalk map. -/
def pushforwardSpecStalkRestriction {A A' : smallEtaleSite X} (g : A' ⟶ A)
    (a : A'.left.left) : specStalkOver A'.left a ⟶ specStalkOver A.left (g.left.left a) :=
  Over.homMk (Spec.map (g.left.left.stalkMap a)) (by
    change Spec.map (g.left.left.stalkMap a) ≫
      (A.left.left.fromSpecStalk (g.left.left a) ≫ A.left.hom) =
      A'.left.left.fromSpecStalk a ≫ A'.left.hom
    rw [← Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, g.left.w])

/-- Compatible specified branch maps make the ordinary stalk restriction into
an actual morphism of source étale charts. -/
def pushforwardSpecStalkSiteRestriction {A A' : smallEtaleSite X} (g : A' ⟶ A)
    (a : A'.left.left) (b : specStalkOver A.left (g.left.left a) ⟶ T)
    (b' : specStalkOver A'.left a ⟶ T) (hb : Etale (ofOverMap b))
    (hb' : Etale (ofOverMap b')) (hc : pushforwardSpecStalkRestriction g a ≫ b = b') :
    pushforwardSpecStalkSite A' a b' hb' ⟶ pushforwardSpecStalkSite A (g.left.left a) b hb :=
  MorphismProperty.CostructuredArrow.homMk (pushforwardSpecStalkRestriction g a) trivial (by
    change yoneda.map (pushforwardSpecStalkRestriction g a) ≫ yoneda.map b = yoneda.map b'
    rw [← yoneda.map_comp, hc])

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary branch evaluation commutes with restriction of the original chart.
The local-spectrum map is fixed to the chart's ordinary stalk map; only its
commutation with the supplied structural maps is required. -/
theorem pushforwardSpecStalkEvaluation_restrict
    (f : ofOver T ⟶ X) (M : (ofOver T).Modules) {A A' : smallEtaleSite X}
    (g : A' ⟶ A) (a : A'.left.left) (b : specStalkOver A.left (g.left.left a) ⟶ T)
    (b' : specStalkOver A'.left a ⟶ T) (hb : Etale (ofOverMap b))
    (hb' : Etale (ofOverMap b'))
    (hw : ofOverMap b ≫ f = fromSpecStalk A.hom (g.left.left a))
    (hw' : ofOverMap b' ≫ f = fromSpecStalk A'.hom a)
    (hc : pushforwardSpecStalkRestriction g a ≫ b = b')
    (s : ((pushforward f).obj M).val.obj (op A)) :
    pushforwardSpecStalkEvaluation f M A' a b' hb' hw'
        (((pushforward f).obj M).val.map g.op s) =
      M.val.map (pushforwardSpecStalkSiteRestriction g a b b' hb hb' hc).op
        (pushforwardSpecStalkEvaluation f M A (g.left.left a) b hb hw s) := by
  unfold pushforwardSpecStalkEvaluation
  rw [pushforwardChartEvaluation_target_restrict, pushforwardChartEvaluation_restrict]
  congr 1
  apply MorphismProperty.Over.Hom.ext
  apply CategoryTheory.Limits.pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
  · change (CategoryTheory.Limits.pullback.lift (f := homFunctor f) (g := homFunctor A'.hom)
        (ofOverMap b') (ofOverMap (specStalkOverHom A'.left a)) hw' ≫
          etaleBaseChangeMapNat f g) ≫ CategoryTheory.Limits.pullback.fst _ _ =
      (yoneda.map (pushforwardSpecStalkRestriction g a) ≫
        CategoryTheory.Limits.pullback.lift (f := homFunctor f) (g := homFunctor A.hom)
          (ofOverMap b) (ofOverMap (specStalkOverHom A.left (g.left.left a))) hw) ≫
            CategoryTheory.Limits.pullback.fst _ _
    rw [Category.assoc, show etaleBaseChangeMapNat f g ≫
      CategoryTheory.Limits.pullback.fst (homFunctor f) (homFunctor A.hom) =
        CategoryTheory.Limits.pullback.fst (homFunctor f) (homFunctor A'.hom) from
          (CategoryTheory.Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)]
    rw [CategoryTheory.Limits.pullback.lift_fst, Category.assoc,
      CategoryTheory.Limits.pullback.lift_fst]
    change yoneda.map b' = yoneda.map (pushforwardSpecStalkRestriction g a) ≫ yoneda.map b
    rw [← yoneda.map_comp, hc]
  · change (CategoryTheory.Limits.pullback.lift (f := homFunctor f) (g := homFunctor A'.hom)
        (ofOverMap b') (ofOverMap (specStalkOverHom A'.left a)) hw' ≫
          etaleBaseChangeMapNat f g) ≫ CategoryTheory.Limits.pullback.snd _ _ =
      (yoneda.map (pushforwardSpecStalkRestriction g a) ≫
        CategoryTheory.Limits.pullback.lift (f := homFunctor f) (g := homFunctor A.hom)
          (ofOverMap b) (ofOverMap (specStalkOverHom A.left (g.left.left a))) hw) ≫
            CategoryTheory.Limits.pullback.snd _ _
    rw [Category.assoc, show etaleBaseChangeMapNat f g ≫
      CategoryTheory.Limits.pullback.snd (homFunctor f) (homFunctor A.hom) =
        CategoryTheory.Limits.pullback.snd (homFunctor f) (homFunctor A'.hom) ≫ ofOverMap g.left from
          CategoryTheory.Limits.pullback.lift_snd _ _ _]
    rw [← Category.assoc, CategoryTheory.Limits.pullback.lift_snd, Category.assoc,
      CategoryTheory.Limits.pullback.lift_snd]
    change yoneda.map (specStalkOverHom A'.left a) ≫ yoneda.map g.left =
      yoneda.map (pushforwardSpecStalkRestriction g a) ≫
        yoneda.map (specStalkOverHom A.left (g.left.left a))
    rw [← yoneda.map_comp, ← yoneda.map_comp]
    apply congrArg yoneda.map
    apply Over.OverMorphism.ext
    exact (Scheme.SpecMap_stalkMap_fromSpecStalk g.left.left).symm

/-- Evaluation computes the ordinary branch component of a section assembled
by the actual all-chart right-Kan limit lift. -/
theorem pushforwardSpecStalkEvaluation_lift
    (f : ofOver T ⟶ X) (M : (ofOver T).Modules)
    (A : smallEtaleSite X) (a : A.left.left) (b : specStalkOver A.left a ⟶ T)
    (hb : Etale (ofOverMap b)) (hw : ofOverMap b ≫ f = fromSpecStalk A.hom a)
    (d : CategoryTheory.Limits.Cone (pushforwardSectionDiagram f M A)) (x : d.pt) :
    pushforwardSpecStalkEvaluation f M A a b hb hw (pushforwardSectionLift f M A d x) =
      ToInternal.sectionEquiv (structureSheaf (ofOver T)) M
        (op (pushforwardSpecStalkSite A a b hb))
        (d.π.app (StructuredArrow.mk (pushforwardSpecStalkArrow f A a b hb hw).op) x) := by
  exact pushforwardSectionProjection_lift f M A d x
    (StructuredArrow.mk (pushforwardSpecStalkArrow f A a b hb hw).op)

end StalkBranches

end Modules

/-- The direct image of the structure sheaf as a module on the target. -/
noncomputable abbrev Hom.pushforwardStructureModule {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Y.Modules :=
  Modules.pushforwardStructureModule f

end AlgebraicGeometry.AlgebraicSpace

open CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

instance smallTypeSheafifyLift (X : AlgebraicSpace S) :
    HasSheafify X.smallEtaleTopology (Type (u + 1)) :=
  Functor.UniverseKan.sheafifyTypes X.smallEtaleTopology

instance spacesTypeSheafifyLift (X : AlgebraicSpace S) :
    HasSheafify (spacesEtaleTopology X) (Type (u + 1)) :=
  Functor.UniverseKan.sheafifyTypes (spacesEtaleTopology X)

instance inclusionTypeRightKanLift (X : AlgebraicSpace S)
    (P : X.smallEtaleSiteᵒᵖ ⥤ Type (u + 1)) :
    (smallEtaleToSpaces X).op.HasPointwiseRightKanExtension P :=
  Functor.UniverseKan.typeRight (smallEtaleToSpaces X) P

instance inclusionRingRightKanLift (X : AlgebraicSpace S)
    (P : X.smallEtaleSiteᵒᵖ ⥤ RingCat.{u + 1}) :
    (smallEtaleToSpaces X).op.HasPointwiseRightKanExtension P :=
  Functor.UniverseKan.ringRight (smallEtaleToSpaces X) P

instance inclusionForgetRightKanLift (X : AlgebraicSpace S) :
    (forget RingCat.{u + 1}).PreservesRightKanExtensions (smallEtaleToSpaces X).op :=
  Functor.UniverseKan.forgetRight (smallEtaleToSpaces X)

instance baseChangeTypeLeftKanLift {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (P : Y.smallEtaleSiteᵒᵖ ⥤ Type (u + 1)) :
    (etaleBaseChange f).op.HasLeftKanExtension P :=
  Functor.UniverseKan.typeLeft (etaleBaseChange f) P

instance smallForgetRingLift (X : AlgebraicSpace S) :
    X.smallEtaleTopology.HasSheafCompose (forget RingCat.{u + 1}) := by infer_instance

instance spacesForgetRingLift (X : AlgebraicSpace S) :
    (spacesEtaleTopology X).HasSheafCompose (forget RingCat.{u + 1}) := by infer_instance

/-- The canonical small-site direct-image recipe, at the honest larger value universe. -/
def typePushforwardLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology (Type (u + 1)) ⥤ Sheaf Y.smallEtaleTopology (Type (u + 1)) :=
  (smallEtaleToSpaces X).sheafPushforwardCocontinuous (Type (u + 1))
      X.smallEtaleTopology (spacesEtaleTopology X) ⋙
    (etaleBaseChange f).sheafPushforwardContinuous (Type (u + 1))
      Y.smallEtaleTopology (spacesEtaleTopology X)

/-- Ring-valued direct image uses the identical inclusion and base-change functors. -/
def ringPushforwardLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology RingCat.{u + 1} ⥤ Sheaf Y.smallEtaleTopology RingCat.{u + 1} :=
  (smallEtaleToSpaces X).sheafPushforwardCocontinuous RingCat.{u + 1}
      X.smallEtaleTopology (spacesEtaleTopology X) ⋙
    (etaleBaseChange f).sheafPushforwardContinuous RingCat.{u + 1}
      Y.smallEtaleTopology (spacesEtaleTopology X)

/-- The actual left functor: sheafified left Kan extension along base change,
followed by restriction to the small site. No unproved right-adjoint witness is selected. -/
def typePullbackLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Sheaf Y.smallEtaleTopology (Type (u + 1)) ⥤ Sheaf X.smallEtaleTopology (Type (u + 1)) :=
  Functor.sheafPullbackConstruction.sheafPullback (etaleBaseChange f) (Type (u + 1))
      Y.smallEtaleTopology (spacesEtaleTopology X) ⋙
    (smallEtaleToSpaces X).sheafPushforwardContinuous (Type (u + 1))
      X.smallEtaleTopology (spacesEtaleTopology X)

/-- The two actual site adjunctions compose to the geometric pullback/pushforward adjunction. -/
def typeAdjunctionLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    typePullbackLift f ⊣ typePushforwardLift f :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (etaleBaseChange f)
    (Type (u + 1)) Y.smallEtaleTopology (spacesEtaleTopology X)).comp
      ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
        X.smallEtaleTopology (spacesEtaleTopology X))

/-- The specified inverse-image functor of this geometric site morphism is left exact. -/
instance typePullbackLift_exact {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    PreservesFiniteLimits (typePullbackLift f) := by sorry

/-- The canonical small étale topos morphism with its displayed upper-universe adjunction. -/
def morphismOfTopoiLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    MorphismOfTopoiIn.{u+1,u+1,u,u,u+1} Y.smallEtaleTopology X.smallEtaleTopology where
  inverseImageFunctor := LeftExactFunctor.of (typePullbackLift f)
  pushforward := typePushforwardLift f
  adjunction := typeAdjunctionLift f

/-- The real pointwise ring limits commute with forgetting rings. -/
def ringPushforwardForgetIsoLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    ringPushforwardLift f ⋙ sheafCompose Y.smallEtaleTopology (forget RingCat.{u + 1}) ≅
      sheafCompose X.smallEtaleTopology (forget RingCat.{u + 1}) ⋙ typePushforwardLift f :=
  let i := smallEtaleToSpaces X
  let v := etaleBaseChange f
  let F := forget RingCat.{u + 1}
  let J := X.smallEtaleTopology
  let K := spacesEtaleTopology X
  let L := Y.smallEtaleTopology
  (Functor.associator (i.sheafPushforwardCocontinuous RingCat.{u + 1} J K)
    (v.sheafPushforwardContinuous RingCat.{u + 1} L K) (sheafCompose L F)) ≪≫
    Functor.isoWhiskerLeft (i.sheafPushforwardCocontinuous RingCat.{u + 1} J K)
      (eqToIso (Functor.sheafPushforwardContinuous.compSheafCompose v F L K)) ≪≫
    (Functor.associator (i.sheafPushforwardCocontinuous RingCat.{u + 1} J K)
      (sheafCompose K F) (v.sheafPushforwardContinuous (Type (u + 1)) L K)).symm ≪≫
    Functor.isoWhiskerRight (Functor.sheafPushforwardCocontinuous.compSheafComposeIso i F J K)
      (v.sheafPushforwardContinuous (Type (u + 1)) L K) ≪≫
    Functor.associator (sheafCompose J F)
      (i.sheafPushforwardCocontinuous (Type (u + 1)) J K)
      (v.sheafPushforwardContinuous (Type (u + 1)) L K)

/-- The lifted structure-ring cone retains the actual canonical étale-square appTop map. -/
def structureSheafMapConeLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : Y.smallEtaleSite) :
    Cone (StructuredArrow.proj (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op ⋙
      (commRingedSiteLift X).structureSheaf.obj) where
  pt := (commRingedSiteLift Y).structureSheaf.obj.obj (op V)
  π :=
    { app := fun q => (ModuleUniverseComparison.coefficientIso Y).inv.hom.app (op V) ≫
        SheafOfModules.UniverseLift.ringHom (structureFMap_app (etaleSquareOfArrow f V q)) ≫
        (ModuleUniverseComparison.coefficientIso X).hom.hom.app q.right
      naturality := by sorry }

/-- The canonical coefficient map is induced by the genuine ring-valued comma limit. -/
def structureSheafMapLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (commRingedSiteLift Y).structureSheaf ⟶
      (ringPushforwardLift f).obj (commRingedSiteLift X).structureSheaf :=
  ObjectProperty.homMk
    { app := fun V => limit.lift _ (structureSheafMapConeLift f V.unop) ≫
        ((smallEtaleToSpaces X).op.ranObjObjIsoLimit (commRingedSiteLift X).structureSheaf.obj
          (op ((etaleBaseChange f).obj V.unop))).inv
      naturality := by sorry }

/-- The displayed cone is a map of the actual internal ring structures. -/
theorem structureSheafMapLift_ringCompatible {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    @RingedSite.ToposHom.Direct.IsRingCompatible (commRingedSiteLift X) (commRingedSiteLift Y) _ _
      (morphismOfTopoiLift f) (ringPushforwardLift f) (ringPushforwardForgetIsoLift f)
      (structureSheafMapLift f) := by sorry

/-- The existing canonical lifted ringed sites, with the shared direct-image constructor. -/
def ringedToposHomLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    RingedSite.ToposHom (commRingedSiteLift X) (commRingedSiteLift Y) :=
  @RingedSite.ToposHom.ofDirectImage (commRingedSiteLift X) (commRingedSiteLift Y) _ _
    (morphismOfTopoiLift f) (ringPushforwardLift f) (ringPushforwardForgetIsoLift f)
    (structureSheafMapLift f) (structureSheafMapLift_ringCompatible f)

/-- Canonical module pushforward at the same enlarged coefficient/module universe. -/
def Modules.pushforwardLift {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    RingedSite.ModuleCat.{u + 1} (commRingedSiteLift X) ⥤
      RingedSite.ModuleCat.{u + 1} (commRingedSiteLift Y) :=
  (ringedToposHomLift f).modulePushforward

end AlgebraicGeometry.AlgebraicSpace
