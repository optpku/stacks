module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.AffinePullbackComparison

/-! # Comparison of small étale and Zariski quasi-coherent modules on a scheme

The comparison data and tensor coordinates are publicly re-exported from the
low-level RestrictToScheme modules; affine and open-restriction consumers retain
the established public API.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
namespace Modules.SchemeRestriction
variable {S : Scheme.{u}} {T Z : Over S}

open Scheme.Modules.PullbackSections
open CategoryTheory.Sheaf.InternalModule

theorem pullbackComparison_appTop_isIso_affine (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine T.left] [IsAffine Z.left] (hM : M.IsQuasicoherent) :
    IsIso ((pullbackComparison t M).val.app (op ⊤)) := by
  let hM' : ((Modules.restrictToScheme Z).obj M).IsQuasicoherent :=
    Modules.restrictToScheme_isQuasicoherent Z M hM
  letI := hM'
  rw [pullbackComparison_affine_coordinates t M hM']
  rw [sectionsToTensor_eq_affineTensorSectionsIso_inv]
  exact IsIso.comp_isIso'
    (affineTensorSectionsIso t.left ((Modules.restrictToScheme Z).obj M)).isIso_inv
    (pullbackTensorComparison_isIso_affine t M hM)

noncomputable def pullbackTensorComparisonIso (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine T.left] [IsAffine Z.left] (hM : M.IsQuasicoherent) :
    (ModuleCat.extendScalars t.left.appTop.hom).obj
        (sectionModule ((Modules.restrictToScheme Z).obj M)) ≅
      sectionModule ((Modules.restrictToScheme T).obj
        ((Modules.pullback (ofOverMap t)).obj M)) := by
  letI := pullbackTensorComparison_isIso_affine t M hM
  exact asIso (pullbackTensorComparison t M)

/-- The inverse of the actual affine tensor comparison. -/
noncomputable def pullbackTensorComparisonInv (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine T.left] [IsAffine Z.left] (hM : M.IsQuasicoherent) :
    sectionModule ((Modules.restrictToScheme T).obj
      ((Modules.pullback (ofOverMap t)).obj M)) ⟶
      (ModuleCat.extendScalars t.left.appTop.hom).obj
        (sectionModule ((Modules.restrictToScheme Z).obj M)) :=
  (pullbackTensorComparisonIso t M hM).inv

theorem pullbackTensorComparisonInv_hom (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine T.left] [IsAffine Z.left] (hM : M.IsQuasicoherent) :
    pullbackTensorComparisonInv t M hM ≫ pullbackTensorComparison t M = 𝟙 _ := by
  exact (pullbackTensorComparisonIso t M hM).inv_hom_id

theorem pullbackTensorComparison_hom_inv (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine T.left] [IsAffine Z.left] (hM : M.IsQuasicoherent) :
    pullbackTensorComparison t M ≫ pullbackTensorComparisonInv t M hM = 𝟙 _ := by
  exact (pullbackTensorComparisonIso t M hM).hom_inv_id

open scoped TensorProduct ChangeOfRings in
set_option backward.isDefEq.respectTransparency false in
/-- In the affine tensor coordinates, the actual algebraic-space pullback unit
is `m ↦ 1 ⊗ m`. The section on the left is evaluated using the specified
inverse-image-open comparison, not an arbitrary identification of endpoints. -/
theorem pullbackTensorComparisonInv_unit (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine T.left] [IsAffine Z.left] (hM : M.IsQuasicoherent)
    (m : sectionModule ((Modules.restrictToScheme Z).obj M)) :
    (pullbackTensorComparisonInv t M hM).hom
      (show sectionModule ((Modules.restrictToScheme T).obj
          ((Modules.pullback (ofOverMap t)).obj M)) from
        pushforwardComparisonSection t ((Modules.pullback (ofOverMap t)).obj M) ⊤
          ((((Modules.restrictToScheme Z).map
            ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M)).val.app
              (op ⊤)).hom m)) =
      (1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m := by
  have h := congrArg
    (fun k ↦ k.hom ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m))
    (pullbackTensorComparison_hom_inv t M hM)
  change (pullbackTensorComparisonInv t M hM).hom
    ((pullbackTensorComparison t M).hom
      ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m)) = _ at h
  rw [pullbackTensorComparison_tmul, one_smul] at h
  exact h

/-! ## Composition and affine refinement

The comparison on an open refinement must include the pullback of the comparison
on the target.  The following interfaces keep that arrow visible.  In particular,
when `t` is a target open immersion, its comparison is pulled back along `i`.
-/

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Composing the two inverse-image-open coordinates gives the actual composite
coordinate, with the represented-map equality transport retained. Uniqueness follows
from the monomorphism defining the target open. -/
theorem preimageGraphOver_comp {V : Over S} (i : V ⟶ T) (t : T ⟶ Z) (W : Z.left.Opens) :
    Modules.pushforwardCompositeChart (ofOverMap i) (ofOverMap t)
        (preimageGraphOver t W) (preimageGraphOver i (t.left ⁻¹ᵁ W)) ≫
        eqToHom (congrArg (fun f ↦ (etaleBaseChange f).obj (siteObject Z W))
          ((ofOverFunctor S).map_comp i t).symm) =
      preimageGraphOver (i ≫ t) W := by
  letI : Mono (homFunctor (siteObject Z W).hom) := by
    change Mono (yoneda.map (Over.homMk (U := (siteObject Z W).left) (V := Z) W.ι rfl))
    infer_instance
  letI : Mono ((etaleBaseChange (ofOverMap (i ≫ t))).obj (siteObject Z W)).hom := by
    constructor
    intro Q a b h
    exact (cancel_mono (pullback.fst (homFunctor (ofOverMap (i ≫ t)))
      (homFunctor (siteObject Z W).hom))).mp h
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono ((etaleBaseChange (ofOverMap (i ≫ t))).obj (siteObject Z W)).hom).mp
  let c := Modules.pushforwardCompositeChart (ofOverMap i) (ofOverMap t)
      (preimageGraphOver t W) (preimageGraphOver i (t.left ⁻¹ᵁ W)) ≫
      eqToHom (congrArg (fun f ↦ (etaleBaseChange f).obj (siteObject Z W))
        ((ofOverFunctor S).map_comp i t).symm)
  exact c.w.trans (preimageGraphOver (i ≫ t) W).w.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Composition of the actual direct-image comparisons, including the inverse
of both the represented-map transport and the pushforward composition comparison. -/
theorem pushforwardComparisonApp_comp {V : Over S} (i : V ⟶ T) (t : T ⟶ Z)
    (N : (ofOver V).Modules) :
    (Modules.restrictToScheme Z).map
        ((eqToIso (congrArg Modules.pushforward ((ofOverFunctor S).map_comp i t).symm)).inv.app N ≫
          (Modules.pushforwardComp (ofOverMap i) (ofOverMap t)).inv.app N) ≫
        pushforwardComparisonApp t ((Modules.pushforward (ofOverMap i)).obj N) ≫
        (Scheme.Modules.pushforward t.left).map (pushforwardComparisonApp i N) =
      pushforwardComparisonApp (i ≫ t) N ≫
        (Scheme.Modules.pushforwardComp i.left t.left).inv.app
          ((Modules.restrictToScheme V).obj N) := by
  ext W x
  have h := Modules.pushforwardComp_transport_inv_projection (ofOverMap i) (ofOverMap t)
    (ofOverMap (i ≫ t)) ((ofOverFunctor S).map_comp i t).symm
    ((Modules.pushforward (ofOverMap (i ≫ t))).obj N) N (𝟙 _) (𝟙 _)
    (siteObject Z W) (preimageGraphOver t W)
    (preimageGraphOver i (t.left ⁻¹ᵁ W)) x
  rw [preimageGraphOver_comp i t W] at h
  change pushforwardSectionProjection (ofOverMap i) N
      (siteObject T (t.left ⁻¹ᵁ W))
      (StructuredArrow.mk (preimageGraphOver i (t.left ⁻¹ᵁ W)).op)
      (pushforwardSectionProjection (ofOverMap t)
        ((Modules.pushforward (ofOverMap i)).obj N) (siteObject Z W)
        (StructuredArrow.mk (preimageGraphOver t W).op)
        (((eqToIso (congrArg Modules.pushforward ((ofOverFunctor S).map_comp i t).symm)).inv.app N ≫
          (Modules.pushforwardComp (ofOverMap i) (ofOverMap t)).inv.app N).val.app
            (op (siteObject Z W)) x)) =
    pushforwardSectionProjection (ofOverMap (i ≫ t)) N (siteObject Z W)
      (StructuredArrow.mk (preimageGraphOver (i ≫ t) W).op) x
  simp only [Category.id_comp, SheafOfModules.id_val,
    PresheafOfModules.id_app, _root_.ModuleCat.id_apply] at h
  convert! h using 1

/-- Composition of actual represented pullbacks, including transport from the
composite of represented maps to the represented composite. -/
def representedPullbackCompIso {V : Over S} (i : V ⟶ T) (t : T ⟶ Z) :
    Modules.pullback (ofOverMap t) ⋙ Modules.pullback (ofOverMap i) ≅
      Modules.pullback (ofOverMap (i ≫ t)) :=
  Modules.pullbackCompIso (ofOverMap i) (ofOverMap t) ≪≫
    eqToIso (congrArg Modules.pullback ((ofOverFunctor S).map_comp i t).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The actual represented composition comparison transposes to the composite
unit followed by the inverse equality transport and inverse pushforward comparison. -/
theorem representedPullbackCompIso_homEquiv {V : Over S} (i : V ⟶ T) (t : T ⟶ Z)
    (M : (ofOver Z).Modules) :
    (Modules.pullbackPushforwardAdjunction (ofOverMap t)).homEquiv _ _
        ((Modules.pullbackPushforwardAdjunction (ofOverMap i)).homEquiv _ _
          ((representedPullbackCompIso i t).hom.app M)) =
      (Modules.pullbackPushforwardAdjunction (ofOverMap (i ≫ t))).unit.app M ≫
        (eqToIso (congrArg Modules.pushforward ((ofOverFunctor S).map_comp i t).symm)).inv.app
          ((Modules.pullback (ofOverMap (i ≫ t))).obj M) ≫
        (Modules.pushforwardComp (ofOverMap i) (ofOverMap t)).inv.app
          ((Modules.pullback (ofOverMap (i ≫ t))).obj M) := by
  simp only [representedPullbackCompIso, Iso.trans_hom, NatTrans.comp_app]
  erw [Adjunction.geometricMate_comp_homEquiv
    (Modules.pullbackPushforwardAdjunction (ofOverMap t))
    (Modules.pullbackPushforwardAdjunction (ofOverMap i))
    (Modules.pullbackPushforwardAdjunction (ofOverMap i ≫ ofOverMap t))
    (Modules.pushforwardComp (ofOverMap i) (ofOverMap t))]
  have h := Adjunction.geometricMate_transport_homEquiv
    (fun f : ofOver V ⟶ ofOver Z ↦ Modules.pullback f)
    (fun f : ofOver V ⟶ ofOver Z ↦ Modules.pushforward f)
    (fun f : ofOver V ⟶ ofOver Z ↦ Modules.pullbackPushforwardAdjunction f)
    ((ofOverFunctor S).map_comp i t).symm M
    ((Modules.pullback (ofOverMap (i ≫ t))).obj M) (𝟙 _)
  conv at h =>
    lhs
    rw [Category.comp_id]
  let N := (Modules.pullback (ofOverMap (i ≫ t))).obj M
  let d := (eqToIso (congrArg Modules.pushforward
    ((ofOverFunctor S).map_comp i t).symm)).inv.app N
  let c := (Modules.pushforwardComp (ofOverMap i) (ofOverMap t)).inv.app N
  have hh := (congrArg (fun k ↦ k ≫ c) h).trans (Category.assoc _ _ _)
  calc
    _ = (Modules.pullbackPushforwardAdjunction (ofOverMap (i ≫ t))).homEquiv M N
        (𝟙 _) ≫ d ≫ c := by
      convert! hh using 1
    _ = _ := by
      convert! congrArg (fun k ↦ k ≫ d ≫ c)
        ((Modules.pullbackPushforwardAdjunction (ofOverMap (i ≫ t))).homEquiv_id M) using 1

set_option backward.defeqAttrib.useBackward true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mate respects composition.  For a source open immersion `i`, this is
source refinement.  For a target open immersion `t`, it explicitly includes
actual pullback of the target restriction comparison along `i`.
The equality concerns the specified mates, without any invertibility assumption. -/
theorem pullbackComparison_comp {V : Over S} (i : V ⟶ T) (t : T ⟶ Z)
    (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullbackComp i.left t.left).hom.app
        ((Modules.restrictToScheme Z).obj M) ≫ pullbackComparison (i ≫ t) M =
      (Scheme.Modules.pullback i.left).map (pullbackComparison t M) ≫
        pullbackComparison i ((Modules.pullback (ofOverMap t)).obj M) ≫
        (Modules.restrictToScheme V).map ((representedPullbackCompIso i t).hom.app M) := by
  let N := (Modules.pullback (ofOverMap (i ≫ t))).obj M
  have hr :
      (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _
          ((Scheme.Modules.pullbackPushforwardAdjunction i.left).homEquiv _ _
            ((Scheme.Modules.pullback i.left).map (pullbackComparison t M) ≫
              pullbackComparison i ((Modules.pullback (ofOverMap t)).obj M) ≫
              (Modules.restrictToScheme V).map ((representedPullbackCompIso i t).hom.app M))) =
        (Modules.restrictToScheme Z).map
            ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).homEquiv _ _
              ((Modules.pullbackPushforwardAdjunction (ofOverMap i)).homEquiv _ _
                ((representedPullbackCompIso i t).hom.app M))) ≫
          pushforwardComparisonApp t ((Modules.pushforward (ofOverMap i)).obj N) ≫
          (Scheme.Modules.pushforward t.left).map (pushforwardComparisonApp i N) := by
    rw [Adjunction.homEquiv_naturality_left, pullbackComparison_homEquiv]
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
      pullbackComparison_homEquiv]
    exact Category.assoc _ _ _
  apply (((Scheme.Modules.pullbackPushforwardAdjunction t.left).comp
    (Scheme.Modules.pullbackPushforwardAdjunction i.left)).homEquiv _ _).injective
  rw [Adjunction.comp_homEquiv]
  erw [Adjunction.geometricMate_comp_homEquiv
    (Scheme.Modules.pullbackPushforwardAdjunction t.left)
    (Scheme.Modules.pullbackPushforwardAdjunction i.left)
    (Scheme.Modules.pullbackPushforwardAdjunction (i.left ≫ t.left))
    (Scheme.Modules.pushforwardComp i.left t.left), hr,
    representedPullbackCompIso_homEquiv]
  change ((Scheme.Modules.pullbackPushforwardAdjunction (i ≫ t).left).unit.app
      ((Modules.restrictToScheme Z).obj M) ≫
      (Scheme.Modules.pushforward (i ≫ t).left).map (pullbackComparison (i ≫ t) M)) ≫
      (Scheme.Modules.pushforwardComp i.left t.left).inv.app
        ((Modules.restrictToScheme V).obj N) = _
  rw [pullbackComparison_unit]
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun k ↦ (Modules.restrictToScheme Z).map
      ((Modules.pullbackPushforwardAdjunction (ofOverMap (i ≫ t))).unit.app M) ≫ k)
      (pushforwardComparisonApp_comp i t N).symm

set_option backward.isDefEq.respectTransparency false in
/-- The affine inverse of the actual mate component, obtained solely from the
named affine tensor certificate, independently of the general isomorphism theorem. -/
def pullbackComparisonAppTopIso_affine (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine T.left] [IsAffine Z.left] (hM : M.IsQuasicoherent) :
    sectionModule ((Scheme.Modules.pullback t.left).obj
      ((Modules.restrictToScheme Z).obj M)) ≅
    sectionModule ((Modules.restrictToScheme T).obj
      ((Modules.pullback (ofOverMap t)).obj M)) := by
  letI := pullbackComparison_appTop_isIso_affine t M hM
  exact asIso ((pullbackComparison t M).val.app (op ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- The inverse coordinate identification uses the inverse of the specified tensor map. -/
theorem pullbackComparisonAppTopIso_affine_inv (t : T ⟶ Z)
    (M : (ofOver Z).Modules) [IsAffine T.left] [IsAffine Z.left]
    (hM : M.IsQuasicoherent) :
    (pullbackComparisonAppTopIso_affine t M hM).inv =
      pullbackTensorComparisonInv t M hM ≫
        tensorToSections t.left ((Modules.restrictToScheme Z).obj M) := by
  apply (cancel_mono (pullbackComparisonAppTopIso_affine t M hM).hom).mp
  change _ = (pullbackTensorComparisonInv t M hM ≫
    tensorToSections t.left ((Modules.restrictToScheme Z).obj M)) ≫
      (pullbackComparison t M).val.app (op ⊤)
  rw [Iso.inv_hom_id, Category.assoc, tensorToSections_pullbackComparison,
    pullbackTensorComparisonInv_hom]

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous affine refinement, in the inverse direction.  Both horizontal
inverses are those of actual mate components.  The other two arrows are the
actual pullback of the target comparison and the represented composition comparison.
Taking `i` or `t` to be an affine open immersion gives source or target refinement. -/
theorem pullbackComparison_comp_inv_appTop_affine {V : Over S}
    (i : V ⟶ T) (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine V.left] [IsAffine T.left] [IsAffine Z.left]
    (hM : M.IsQuasicoherent) :
    (pullbackComparisonAppTopIso_affine (i ≫ t) M hM).inv ≫
        ((Scheme.Modules.pullbackComp i.left t.left).inv.app
          ((Modules.restrictToScheme Z).obj M)).val.app (op ⊤) ≫
        ((Scheme.Modules.pullback i.left).map (pullbackComparison t M)).val.app (op ⊤) =
      ((Modules.restrictToScheme V).map
          ((representedPullbackCompIso i t).inv.app M)).val.app (op ⊤) ≫
        (pullbackComparisonAppTopIso_affine i
          ((Modules.pullback (ofOverMap t)).obj M)
          (Modules.pullback_quasiCoherentModuleProperty (ofOverMap t) hM)).inv := by
  let c := pullbackComparisonAppTopIso_affine (i ≫ t) M hM
  let d := pullbackComparisonAppTopIso_affine i
    ((Modules.pullback (ofOverMap t)).obj M)
    (Modules.pullback_quasiCoherentModuleProperty (ofOverMap t) hM)
  let a := (Scheme.Modules.pullbackComp i.left t.left).app
    ((Modules.restrictToScheme Z).obj M)
  let b := (Modules.restrictToScheme V).mapIso ((representedPullbackCompIso i t).app M)
  let btop :
      sectionModule ((Modules.restrictToScheme V).obj
        ((Modules.pullback (ofOverMap i)).obj ((Modules.pullback (ofOverMap t)).obj M))) ≅
      sectionModule ((Modules.restrictToScheme V).obj
        ((Modules.pullback (ofOverMap (i ≫ t))).obj M)) := by
    exact { hom := b.hom.val.app (op ⊤), inv := b.inv.val.app (op ⊤)
            hom_inv_id := by
              change (b.hom ≫ b.inv).val.app (op ⊤) = _
              rw [b.hom_inv_id]
              rfl
            inv_hom_id := by
              change (b.inv ≫ b.hom).val.app (op ⊤) = _
              rw [b.inv_hom_id]
              rfl }
  have h := congrArg (fun k ↦ k.val.app (op ⊤)) (pullbackComparison_comp i t M)
  change a.hom.val.app (op ⊤) ≫ c.hom =
    ((Scheme.Modules.pullback i.left).map (pullbackComparison t M)).val.app (op ⊤) ≫
      d.hom ≫ b.hom.val.app (op ⊤) at h
  change c.inv ≫ a.inv.val.app (op ⊤) ≫
    ((Scheme.Modules.pullback i.left).map (pullbackComparison t M)).val.app (op ⊤) =
      b.inv.val.app (op ⊤) ≫ d.inv
  apply (cancel_mono d.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  suffices hpost :
      (c.inv ≫ a.inv.val.app (op ⊤) ≫
        ((Scheme.Modules.pullback i.left).map (pullbackComparison t M)).val.app (op ⊤) ≫
        d.hom) ≫ btop.hom = b.inv.val.app (op ⊤) ≫ btop.hom by
    have hh := congrArg (fun k ↦ k ≫ btop.inv) hpost
    simp only [Category.assoc, btop.hom_inv_id] at hh
    erw [Category.comp_id] at hh
    try erw [Category.comp_id] at hh
    exact hh
  simp only [Category.assoc]
  rw [← h]
  have ha : a.inv.val.app (op ⊤) ≫ a.hom.val.app (op ⊤) = 𝟙 _ := by
    change (a.inv ≫ a.hom).val.app (op ⊤) = _
    rw [a.inv_hom_id]
    rfl
  have hb : b.inv.val.app (op ⊤) ≫ b.hom.val.app (op ⊤) = 𝟙 _ := by
    change (b.inv ≫ b.hom).val.app (op ⊤) = _
    rw [b.inv_hom_id]
    rfl
  have ha' : a.inv.val.app (op ⊤) ≫ a.hom.val.app (op ⊤) ≫ c.hom = c.hom := by
    rw [← Category.assoc, ha, Category.id_comp]
  simp only [Category.assoc, ha', Iso.inv_hom_id]
  change 𝟙 _ = b.inv.val.app (op ⊤) ≫ b.hom.val.app (op ⊤)
  exact hb.symm

/-- The restriction comparison for an actual open immersion of represented schemes.
Its forward map first uses the canonical restriction/pullback identification. -/
def openRestrictionComparison (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left]
    (M : (ofOver Z).Modules) :
    (Scheme.Modules.restrictFunctor t.left).obj ((Modules.restrictToScheme Z).obj M) ⟶
      (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M) :=
  (Scheme.Modules.restrictFunctorIsoPullback t.left).hom.app
    ((Modules.restrictToScheme Z).obj M) ≫ pullbackComparison t M

/-- The scheme pullback along an open immersion is its actual restriction.
This comparison is valid for every module, without a quasi-coherence hypothesis. -/
def schemePullbackOpenRestrictionIso (t : T ⟶ Z)
    [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullback t.left).obj ((Modules.restrictToScheme Z).obj M) ≅
      (Scheme.Modules.restrictFunctor t.left).obj ((Modules.restrictToScheme Z).obj M) :=
  ((Scheme.Modules.restrictFunctorIsoPullback t.left).app
    ((Modules.restrictToScheme Z).obj M)).symm

namespace OpenRestrictionComparison

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The open chart maps isomorphically to its image chart by the actual scheme isomorphism. -/
def chartIso (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (V : T.left.Opens) :
    (Modules.restrictPostcompose (ofOverMap t)).obj (siteObject T V) ≅
      siteObject Z (t.left ''ᵁ V) := by
  refine MorphismProperty.CostructuredArrow.isoMk
    (Over.isoMk (t.left.isoImage V) ?_) trivial trivial ?_
  · change (t.left.isoImage V).hom ≫ ((t.left ''ᵁ V).ι ≫ Z.hom) = V.ι ≫ T.hom
    rw [← Category.assoc, Scheme.Hom.isoImage_hom_ι, Category.assoc, t.w]
  · change yoneda.map _ ≫ yoneda.map _ = (yoneda.map _ ≫ 𝟙 _) ≫ yoneda.map _
    simp only [Category.comp_id, ← yoneda.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    exact Scheme.Hom.isoImage_hom_ι t.left V

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The image-chart isomorphism preserves the specified coefficient transports. -/
theorem coefficient (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (V : T.left.Opens) :
    (t.left.appIso V).inv ≫ (t.left ''ᵁ V).topIso.inv ≫
        (t.left.isoImage V).hom.appTop = V.topIso.inv := by
  have he : (t.left.isoImage V).hom =
      t.left.resLE (t.left ''ᵁ V) V (t.left.preimage_image_eq V).ge := by
    apply (cancel_mono (t.left ''ᵁ V).ι).mp
    rw [Scheme.Hom.isoImage_hom_ι, Scheme.Hom.resLE_comp_ι]
  have h : (t.left.isoImage V).hom.appTop ≫ V.topIso.hom =
      (t.left ''ᵁ V).topIso.hom ≫ (t.left.appIso V).hom := by
    rw [he, Scheme.Hom.appIso_hom']
    exact (arrowResLEAppIso t.left (t.left ''ᵁ V) V
      (t.left.preimage_image_eq V).ge).hom.w.symm
  apply (cancel_mono V.topIso.hom).mp
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
local instance opensContinuous (Z : Scheme.{u}) :
    (smallEtaleToOpensRingedHom Z).base.IsContinuous
      (Opens.grothendieckTopology Z) Z.smallEtaleTopology :=
  Modules.RestrictToScheme.opensBaseContinuous Z

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
local instance schemeContinuous (Z : Over S) :
    (schemeEtaleRingedHom Z).base.IsContinuous Z.left.smallEtaleTopology
      (smallEtaleTopology (ofOver Z)) :=
  Modules.RestrictToScheme.schemeBaseContinuous Z

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def base (Z : Over S) : Z.left.Opens ⥤ smallEtaleSite (ofOver Z) :=
  (smallEtaleToOpensRingedHom Z.left).base ⋙ (schemeEtaleRingedHom Z).base

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
local instance baseContinuous (Z : Over S) :
    (base Z).IsContinuous (Opens.grothendieckTopology Z.left)
      (smallEtaleTopology (ofOver Z)) :=
  Functor.isContinuous_comp (smallEtaleToOpensRingedHom Z.left).base
    (schemeEtaleRingedHom Z).base (Opens.grothendieckTopology Z.left)
    Z.left.smallEtaleTopology (smallEtaleTopology (ofOver Z))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def ring (Z : Over S) :
    Z.left.ringCatSheaf ⟶ ((base Z).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Z.left) (smallEtaleTopology (ofOver Z))).obj
        (structureSheaf (ofOver Z)) :=
  opensStructureToRingCatSheaf Z.left ≫
    (smallEtaleToOpensRingedHom Z.left).structureSheafMap ≫
    ((smallEtaleToOpensRingedHom Z.left).base.sheafPushforwardContinuous
      RingCat (Opens.grothendieckTopology Z.left) Z.left.smallEtaleTopology).map
        (schemeEtaleRingedHom Z).structureSheafMap

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Normalize the existing scheme restriction using the canonical composition of continuous pushforwards. -/
def nativeIso (Z : Over S) :
    Modules.restrictToScheme Z ≅ SheafOfModules.pushforward (ring Z) := by
  change Modules.toScheme Z ≅ SheafOfModules.pushforward (ring Z)
  exact Functor.isoWhiskerLeft ((schemeEtaleRingedHom Z).modulePushforward)
      (SheafOfModules.pushforwardComp (F := 𝟭 Z.left.Opens)
        (G := (smallEtaleToOpensRingedHom Z.left).base)
        (R := (⟨Scheme.Site.structurePresheaf (Z.left.restrictFunctor ⋙ Over.forget Z.left),
          opensStructurePresheaf_isSheaf Z.left⟩ :
            Sheaf (Opens.grothendieckTopology Z.left) RingCat))
        (R' := (Scheme.Etale.Small.ringedSite Z.left).structureSheaf)
        (opensStructureToRingCatSheaf Z.left)
        (smallEtaleToOpensRingedHom Z.left).structureSheafMap) ≪≫
    SheafOfModules.pushforwardComp
      (F := (smallEtaleToOpensRingedHom Z.left).base)
      (G := (schemeEtaleRingedHom Z).base)
      (R := (Scheme.Etale.Small.ringedSite Z.left).structureSheaf)
      (R' := structureSheaf (ofOver Z))
      (opensStructureToRingCatSheaf Z.left ≫
        (smallEtaleToOpensRingedHom Z.left).structureSheafMap)
      (schemeEtaleRingedHom Z).structureSheafMap

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def schemeRing (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] :
    T.left.ringCatSheaf ⟶ (t.left.opensFunctor.sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology T.left) (Opens.grothendieckTopology Z.left)).obj
        Z.left.ringCatSheaf :=
  let a : T.left.presheaf ⟶ t.left.opensFunctor.op ⋙ Z.left.presheaf :=
    { app V := (t.left.appIso V.unop).inv }
  ⟨Functor.whiskerRight a (forget₂ CommRingCat RingCat)⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def sourceBase (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] :=
  base T ⋙ Modules.restrictPostcompose (ofOverMap t)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def targetBase (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] :=
  t.left.opensFunctor ⋙ base Z

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
local instance sourceContinuous (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] :
    (sourceBase t).IsContinuous (Opens.grothendieckTopology T.left)
      (smallEtaleTopology (ofOver Z)) :=
  Functor.isContinuous_comp (base T) (Modules.restrictPostcompose (ofOverMap t))
    (Opens.grothendieckTopology T.left) (smallEtaleTopology (ofOver T))
    (smallEtaleTopology (ofOver Z))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
local instance targetContinuous (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] :
    (targetBase t).IsContinuous (Opens.grothendieckTopology T.left)
      (smallEtaleTopology (ofOver Z)) :=
  Functor.isContinuous_comp t.left.opensFunctor (base Z)
    (Opens.grothendieckTopology T.left) (Opens.grothendieckTopology Z.left)
    (smallEtaleTopology (ofOver Z))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def sourceRing (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] :
    T.left.ringCatSheaf ⟶ ((sourceBase t).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology T.left) (smallEtaleTopology (ofOver Z))).obj
        (structureSheaf (ofOver Z)) :=
  ring T ≫ ((base T).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology T.left) (smallEtaleTopology (ofOver T))).map
      (Modules.restrictStructureMap (ofOverMap t))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def targetRing (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] :
    T.left.ringCatSheaf ⟶ ((targetBase t).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology T.left) (smallEtaleTopology (ofOver Z))).obj
        (structureSheaf (ofOver Z)) :=
  schemeRing t ≫ (t.left.opensFunctor.sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology T.left) (Opens.grothendieckTopology Z.left)).map (ring Z)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def baseIso (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] : sourceBase t ≅ targetBase t :=
  NatIso.ofComponents (fun V => chartIso t V) (by
    intro V W i
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Over.OverMorphism.ext
    exact (Scheme.Hom.isoImage_hom_homOfLE t.left V W (leOfHom i)).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem ringSquare (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] :
    targetRing t ≫
      (Functor.sheafPushforwardContinuousNatTrans (baseIso t).hom RingCat
        (Opens.grothendieckTopology T.left) (smallEtaleTopology (ofOver Z))).app
          (structureSheaf (ofOver Z)) = sourceRing t := by
  apply ObjectProperty.hom_ext _
  ext V r
  change ((t.left.isoImage V.unop).hom.appTop.hom
    ((t.left ''ᵁ V.unop).topIso.inv.hom ((t.left.appIso V.unop).inv.hom r))) =
      (Scheme.Opens.topIso (X := T.left) V.unop).inv.hom r
  exact congrArg (fun k => k.hom r) (coefficient t V.unop)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The actual two-sided comparison between scheme open restriction and étale open restriction. -/
def restrictionNatIso (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] :
    Modules.restrictToScheme Z ⋙ Scheme.Modules.restrictFunctor t.left ≅
      Modules.restrictFunctor (ofOverMap t) ⋙ Modules.restrictToScheme T :=
  Functor.isoWhiskerRight (nativeIso Z) (Scheme.Modules.restrictFunctor t.left) ≪≫
    SheafOfModules.pushforwardComp (schemeRing t) (ring Z) ≪≫
    SheafOfModules.pushforwardCongr₂ (φ := targetRing t) (baseIso t) (ringSquare t) ≪≫
    (SheafOfModules.pushforwardComp (ring T)
      (Modules.restrictStructureMap (ofOverMap t))).symm ≪≫
    Functor.isoWhiskerLeft (Modules.restrictFunctor (ofOverMap t)) (nativeIso T).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def restrictionIso (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (M : (ofOver Z).Modules) :
    (Scheme.Modules.restrictFunctor t.left).obj ((Modules.restrictToScheme Z).obj M) ≅
      (Modules.restrictToScheme T).obj ((Modules.restrictFunctor (ofOverMap t)).obj M) :=
  (restrictionNatIso t).app M

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The image-chart map on a preimage open is the graph map used by the pullback unit. -/
theorem preimage_site_comp (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (V : Z.left.Opens) :
    (baseIso t).hom.app (t.left ⁻¹ᵁ V) ≫
        (base Z).map (homOfLE (t.left.image_preimage_le V)) =
      Modules.restrictPostcomposeHomOfSquare (ofOverMap t)
        (etaleSquareOfArrow (ofOverMap t) (siteObject Z V)
          (StructuredArrow.mk (preimageGraphOver t V).op)) := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Over.OverMorphism.ext
  change (t.left.isoImage (t.left ⁻¹ᵁ V)).hom ≫
      Z.left.homOfLE (t.left.image_preimage_le V) =
    (yonedaEquiv ((preimageGraphOver t V).left ≫
      etaleBaseChangeSnd (ofOverMap t) (siteObject Z V))).left
  rw [Modules.RestrictToScheme.preimageGraph_schemeMap]
  exact (Scheme.Hom.isoImage_preimage_hom_homOfLE t.left V).trans
    (Scheme.Hom.resLE_eq_morphismRestrict t.left).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- The actual restriction isomorphism identifies the two restriction-adjunction units. -/
theorem restrictionIso_unit (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left]
    (M : (ofOver Z).Modules) :
    (Scheme.Modules.restrictAdjunction t.left).unit.app ((Modules.restrictToScheme Z).obj M) ≫
        (Scheme.Modules.pushforward t.left).map (restrictionIso t M).hom =
      (Modules.restrictToScheme Z).map ((Modules.restrictAdjunction (ofOverMap t)).unit.app M) ≫
        pushforwardComparisonApp t ((Modules.restrictFunctor (ofOverMap t)).obj M) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext x
  let V : Z.left.Opens := U.unop
  let G := (Modules.restrictFunctor (ofOverMap t)).obj M
  let A := siteObject Z V
  let B := siteObject T (t.left ⁻¹ᵁ V)
  apply (schemePushforwardSectionEquiv t ((Modules.restrictToScheme T).obj G) V).injective
  apply (sectionEquiv T G (t.left ⁻¹ᵁ V)).injective
  have h := congrArg (fun k =>
      ToInternal.sectionEquiv (structureSheaf (ofOver T)) G (op B)
        (k ((ToInternal.sectionEquiv (structureSheaf (ofOver Z)) M (op A)).symm
          (sectionEquiv Z M V x))))
    (Modules.restrictAdjunction_unit_evaluation (ofOverMap t) M
      (siteObject Z V) (preimageGraphOver t V))
  change _ = (Modules.restrictAppIso M (ofOverMap t) B).inv.hom
    (M.val.map
      (Modules.restrictPostcomposeHomOfSquare (ofOverMap t)
        (etaleSquareOfArrow (ofOverMap t) (siteObject Z V)
          (StructuredArrow.mk (preimageGraphOver t V).op))).op
      (sectionEquiv Z M V x)) at h
  have he : sectionEquiv T G (t.left ⁻¹ᵁ V)
      (pushforwardSection t G V
        (((Modules.restrictToScheme Z).map
          ((Modules.restrictAdjunction (ofOverMap t)).unit.app M)).val.app (op V) x)) =
      (Modules.restrictAppIso M (ofOverMap t) B).inv.hom
        (M.val.map
          (Modules.restrictPostcomposeHomOfSquare (ofOverMap t)
            (etaleSquareOfArrow (ofOverMap t) (siteObject Z V)
              (StructuredArrow.mk (preimageGraphOver t V).op))).op
          (sectionEquiv Z M V x)) := by
    dsimp only [pushforwardSection, Modules.RestrictToScheme.pushforwardSection]
    rw [Modules.pullbackComparison_forget_hom]
    erw [Modules.RestrictToScheme.sectionEquiv_map]
    exact h
  change (Modules.restrictAppIso M (ofOverMap t) B).inv.hom
      ((M.val.presheaf.map ((base Z).map
          (homOfLE (t.left.image_preimage_le V))).op ≫
        M.val.presheaf.map ((baseIso t).hom.app (t.left ⁻¹ᵁ V)).op)
        (sectionEquiv Z M V x)) =
    sectionEquiv T G (t.left ⁻¹ᵁ V)
      (pushforwardSection t G V
        (((Modules.restrictToScheme Z).map
          ((Modules.restrictAdjunction (ofOverMap t)).unit.app M)).val.app (op V) x))
  rw [he]
  have hh := congrArg (fun k => (Modules.restrictAppIso M (ofOverMap t) B).inv.hom
      ((M.val.presheaf.map k.op).hom (sectionEquiv Z M V x))) (preimage_site_comp t V)
  simp only [op_comp, Functor.map_comp] at hh
  convert! hh using 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Compose actual open restriction with the étale restriction/pullback adjunction comparison. -/
def comparisonIso (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (M : (ofOver Z).Modules) :
    (Scheme.Modules.restrictFunctor t.left).obj ((Modules.restrictToScheme Z).obj M) ≅
      (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M) :=
  restrictionIso t M ≪≫ (Modules.restrictToScheme T).mapIso
    ((Modules.restrictFunctorIsoPullback (ofOverMap t)).app M)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The actual open comparison satisfies the unit square characterizing the pullback mate. -/
theorem comparisonIso_unit (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left]
    (M : (ofOver Z).Modules) :
    (Scheme.Modules.restrictAdjunction t.left).unit.app ((Modules.restrictToScheme Z).obj M) ≫
        (Scheme.Modules.pushforward t.left).map (comparisonIso t M).hom =
      (Modules.restrictToScheme Z).map
          ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
        pushforwardComparisonApp t ((Modules.pullback (ofOverMap t)).obj M) := by
  dsimp only [comparisonIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [Functor.map_comp, ← Category.assoc, restrictionIso_unit,
    Category.assoc, ← pushforwardComparisonApp_naturality,
    ← Category.assoc, ← Functor.map_comp, Modules.restrictFunctorIsoPullback_spec]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The constructed forward map is the original restriction comparison, by the unit square. -/
theorem comparisonIso_hom (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left]
    (M : (ofOver Z).Modules) :
    (comparisonIso t M).hom = openRestrictionComparison t M := by
  apply ((Scheme.Modules.restrictAdjunction t.left).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, comparisonIso_unit]
  change _ = (Scheme.Modules.restrictAdjunction t.left).unit.app
      ((Modules.restrictToScheme Z).obj M) ≫
    (Scheme.Modules.pushforward t.left).map
      ((Scheme.Modules.restrictFunctorIsoPullback t.left).hom.app
        ((Modules.restrictToScheme Z).obj M) ≫ pullbackComparison t M)
  have hs : (Scheme.Modules.restrictAdjunction t.left).unit.app
        ((Modules.restrictToScheme Z).obj M) ≫
      (Scheme.Modules.pushforward t.left).map
        ((Scheme.Modules.restrictFunctorIsoPullback t.left).hom.app
          ((Modules.restrictToScheme Z).obj M)) =
      (Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
        ((Modules.restrictToScheme Z).obj M) :=
    Adjunction.unit_leftAdjointUniq_hom_app
      (Scheme.Modules.restrictAdjunction t.left)
      (Scheme.Modules.pullbackPushforwardAdjunction t.left) _
  rw [Functor.map_comp, ← Category.assoc, hs, pullbackComparison_unit]

theorem comparison_isIso (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left]
    (M : (ofOver Z).Modules) : IsIso (openRestrictionComparison t M) := by
  rw [← comparisonIso_hom]
  infer_instance

end OpenRestrictionComparison

/-- Restriction of the actual algebraic-space pullback is the common open restriction.
The inverse comes from the image-chart isomorphism and the étale restriction adjunction. -/
def spacePullbackOpenRestrictionIso (t : T ⟶ Z)
    [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (M : (ofOver Z).Modules) :
    (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M) ≅
      (Scheme.Modules.restrictFunctor t.left).obj ((Modules.restrictToScheme Z).obj M) :=
  (OpenRestrictionComparison.comparisonIso t M).symm

/-- The canonical isomorphism built from actual open restriction on both sites. -/
def openRestrictionComparisonIso (t : T ⟶ Z)
    [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (M : (ofOver Z).Modules) :
    (Scheme.Modules.restrictFunctor t.left).obj ((Modules.restrictToScheme Z).obj M) ≅
      (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M) :=
  OpenRestrictionComparison.comparisonIso t M

/-- The canonical open-restriction isomorphism has the previously specified mate as its forward map. -/
@[simp]
theorem openRestrictionComparisonIso_hom (t : T ⟶ Z)
    [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (M : (ofOver Z).Modules) :
    (openRestrictionComparisonIso t M).hom = openRestrictionComparison t M :=
  OpenRestrictionComparison.comparisonIso_hom t M

/-- The inverse of the space-side identification is the original open-restriction comparison. -/
@[simp]
theorem spacePullbackOpenRestrictionIso_inv (t : T ⟶ Z)
    [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (M : (ofOver Z).Modules) :
    (spacePullbackOpenRestrictionIso t M).inv = openRestrictionComparison t M :=
  OpenRestrictionComparison.comparisonIso_hom t M

/-- Pullback comparison along an open immersion is invertible for every module.
This proof uses actual open restriction and its unit square. -/
theorem openRestrictionComparison_isIso (t : T ⟶ Z)
    [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (M : (ofOver Z).Modules) :
    IsIso (openRestrictionComparison t M) :=
  OpenRestrictionComparison.comparison_isIso t M

set_option backward.isDefEq.respectTransparency false in
/-- Target-open refinement includes actual pullback of the restriction comparison,
not merely restriction of a forward sheaf morphism. -/
theorem pullbackComparison_target_open {V : Over S} (i : V ⟶ T) (t : T ⟶ Z)
    [_root_.AlgebraicGeometry.IsOpenImmersion t.left] (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullback i.left).map (openRestrictionComparison t M) ≫
        pullbackComparison i ((Modules.pullback (ofOverMap t)).obj M) ≫
        (Modules.restrictToScheme V).map ((representedPullbackCompIso i t).hom.app M) =
      (Scheme.Modules.pullback i.left).map
          ((Scheme.Modules.restrictFunctorIsoPullback t.left).hom.app
            ((Modules.restrictToScheme Z).obj M)) ≫
        (Scheme.Modules.pullbackComp i.left t.left).hom.app
          ((Modules.restrictToScheme Z).obj M) ≫ pullbackComparison (i ≫ t) M := by
  simp only [openRestrictionComparison, Functor.map_comp, Category.assoc]
  rw [← pullbackComparison_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Source-open refinement, using the actual restriction comparison on the
pulled-back algebraic-space module. -/
theorem pullbackComparison_source_open {V : Over S} (i : V ⟶ T) (t : T ⟶ Z)
    [_root_.AlgebraicGeometry.IsOpenImmersion i.left] (M : (ofOver Z).Modules) :
    (Scheme.Modules.restrictFunctor i.left).map (pullbackComparison t M) ≫
        openRestrictionComparison i ((Modules.pullback (ofOverMap t)).obj M) ≫
        (Modules.restrictToScheme V).map ((representedPullbackCompIso i t).hom.app M) =
      (Scheme.Modules.restrictFunctorIsoPullback i.left).hom.app
          ((Scheme.Modules.pullback t.left).obj ((Modules.restrictToScheme Z).obj M)) ≫
        (Scheme.Modules.pullbackComp i.left t.left).hom.app
          ((Modules.restrictToScheme Z).obj M) ≫ pullbackComparison (i ≫ t) M := by
  simp only [openRestrictionComparison, ← Category.assoc]
  rw [(Scheme.Modules.restrictFunctorIsoPullback i.left).hom.naturality]
  simp only [Category.assoc]
  rw [← pullbackComparison_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Inverse compatibility for target-open affine refinement.  The middle arrow
is the actual pullback of `openRestrictionComparison`, and the preceding arrow
is the inverse of the canonical restriction/pullback identification. -/
theorem pullbackComparison_target_open_inv_appTop_affine {V : Over S}
    (i : V ⟶ T) (t : T ⟶ Z) [_root_.AlgebraicGeometry.IsOpenImmersion t.left]
    (M : (ofOver Z).Modules) [IsAffine V.left] [IsAffine T.left] [IsAffine Z.left]
    (hM : M.IsQuasicoherent) :
    (pullbackComparisonAppTopIso_affine (i ≫ t) M hM).inv ≫
        ((Scheme.Modules.pullbackComp i.left t.left).inv.app
          ((Modules.restrictToScheme Z).obj M)).val.app (op ⊤) ≫
        ((Scheme.Modules.pullback i.left).map
          ((Scheme.Modules.restrictFunctorIsoPullback t.left).inv.app
            ((Modules.restrictToScheme Z).obj M))).val.app (op ⊤) ≫
        ((Scheme.Modules.pullback i.left).map
          (openRestrictionComparison t M)).val.app (op ⊤) =
      ((Modules.restrictToScheme V).map
          ((representedPullbackCompIso i t).inv.app M)).val.app (op ⊤) ≫
        (pullbackComparisonAppTopIso_affine i
          ((Modules.pullback (ofOverMap t)).obj M)
          (Modules.pullback_quasiCoherentModuleProperty (ofOverMap t) hM)).inv := by
  have hr : (Scheme.Modules.pullback i.left).map
        ((Scheme.Modules.restrictFunctorIsoPullback t.left).inv.app
          ((Modules.restrictToScheme Z).obj M)) ≫
      (Scheme.Modules.pullback i.left).map (openRestrictionComparison t M) =
      (Scheme.Modules.pullback i.left).map (pullbackComparison t M) := by
    rw [← Functor.map_comp]
    simp [openRestrictionComparison]
  have hr' := congrArg (fun k ↦ k.val.app (op ⊤)) hr
  change _ ≫ _ = _ at hr'
  rw [hr']
  exact pullbackComparison_comp_inv_appTop_affine i t M hM

/-- Invertibility of the specified mate can be checked on any basis of source opens.
The hypothesis concerns its actual components, not isomorphisms of their endpoints. -/
theorem pullbackComparison_isIso_of_basis_app (t : T ⟶ Z) (M : (ofOver Z).Modules)
    {B : Set T.left.Opens} (hB : TopologicalSpace.Opens.IsBasis B)
    (h : ∀ V ∈ B, IsIso ((pullbackComparison t M).val.app (op V))) :
    IsIso (pullbackComparison t M) := by
  have hrange : Set.range (fun V : B ↦ V.val) = B := by
    ext V
    exact ⟨fun ⟨W, hW⟩ ↦ hW ▸ W.property, fun hV ↦ ⟨⟨V, hV⟩, rfl⟩⟩
  letI : IsIso ((SheafOfModules.toSheaf T.left.ringCatSheaf).map
      (pullbackComparison t M)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis
      (B := fun V : B ↦ V.val) (by simpa only [hrange] using hB)
    intro V
    letI := h V.val V.property
    change IsIso ((forget₂ (ModuleCat _) AddCommGrpCat).map
      ((pullbackComparison t M).val.app (op V.val)))
    infer_instance
  have hV (V : T.left.Opensᵒᵖ) : IsIso ((pullbackComparison t M).val.app V) := by
    letI : IsIso ((forget₂ (ModuleCat _) AddCommGrpCat).map
        ((pullbackComparison t M).val.app V)) :=
      inferInstanceAs (IsIso (((sheafToPresheaf _ _).map
        ((SheafOfModules.toSheaf T.left.ringCatSheaf).map
          (pullbackComparison t M))).app V))
    exact isIso_of_reflects_iso ((pullbackComparison t M).val.app V)
      (forget₂ (ModuleCat _) AddCommGrpCat)
  let e : (Scheme.Modules.pullback t.left).obj ((Modules.restrictToScheme Z).obj M) ≅
      (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M) :=
    (SheafOfModules.fullyFaithfulForget T.left.ringCatSheaf).preimageIso
      (PresheafOfModules.isoMk
        (M₁ := ((Scheme.Modules.pullback t.left).obj
          ((Modules.restrictToScheme Z).obj M)).val)
        (M₂ := ((Modules.restrictToScheme T).obj
          ((Modules.pullback (ofOverMap t)).obj M)).val)
        (fun V ↦ @asIso _ _ _ _ ((pullbackComparison t M).val.app V) (hV V))
        (by
          intro V W g
          exact (pullbackComparison t M).val.naturality g))
  have he : e.hom = pullbackComparison t M := by
    ext V
    rfl
  rw [← he]
  infer_instance

/-- Affine-open detection for the actual pullback comparison. -/
theorem pullbackComparison_isIso_of_affine_app (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (h : ∀ V : T.left.Opens, IsAffineOpen V →
      IsIso ((pullbackComparison t M).val.app (op V))) :
    IsIso (pullbackComparison t M) := by
  apply pullbackComparison_isIso_of_basis_app t M T.left.isBasis_affineOpens
  intro V hV
  exact h V hV

/-- First choose an affine target neighbourhood, then an affine source neighbourhood
inside its inverse image. These opens form a basis even when `t` is not affine.
Thus local certificates must be supplied only on this two-stage affine refinement. -/
theorem pullbackComparison_isIso_of_affine_app_over_affine
    (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (h : ∀ U : Z.left.Opens, IsAffineOpen U →
      ∀ V : T.left.Opens, IsAffineOpen V → V ≤ t.left ⁻¹ᵁ U →
        IsIso ((pullbackComparison t M).val.app (op V))) :
    IsIso (pullbackComparison t M) := by
  let B : Set T.left.Opens := {V | IsAffineOpen V ∧
    ∃ U : Z.left.Opens, IsAffineOpen U ∧ V ≤ t.left ⁻¹ᵁ U}
  have hB : TopologicalSpace.Opens.IsBasis B := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro W x hxW
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
      (X := Z.left) (x := t.left x) (U := ⊤) (by trivial)
    obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset
      (X := T.left) (x := x) (U := W ⊓ t.left ⁻¹ᵁ U) ⟨hxW, hxU⟩
    exact ⟨V, ⟨hV, U, hU, le_trans hVW inf_le_right⟩,
      hxV, le_trans hVW inf_le_left⟩
  apply pullbackComparison_isIso_of_basis_app t M hB
  rintro V ⟨hV, U, hU, hVU⟩
  exact h U hU V hV hVU

/-! Two-stage affine descent uses the compatibility of the specified mate with
restriction to an affine target open and an affine source open in its inverse image.
The statement is deliberately about the actual component of `pullbackComparison`,
so it cannot be discharged by an arbitrary isomorphism of the endpoint modules. -/
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem pullbackComparison_app_isIso_of_affine_restriction
    (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (hM : M.IsQuasicoherent)
    (U : Z.left.Opens) (hU : IsAffineOpen U)
    (V : T.left.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ t.left ⁻¹ᵁ U) :
    IsIso ((pullbackComparison t M).val.app (op V)) := by
  let ZU : Over S := Over.mk (U.ι ≫ Z.hom)
  let TV : Over S := Over.mk (V.ι ≫ T.hom)
  let k : ZU ⟶ Z := Over.homMk U.ι rfl
  let j : TV ⟶ T := Over.homMk V.ι rfl
  letI : _root_.AlgebraicGeometry.IsOpenImmersion k.left := by
    change _root_.AlgebraicGeometry.IsOpenImmersion U.ι
    infer_instance
  letI : _root_.AlgebraicGeometry.IsOpenImmersion j.left := by
    change _root_.AlgebraicGeometry.IsOpenImmersion V.ι
    infer_instance
  let s : TV ⟶ ZU := Over.homMk (t.left.resLE U V hVU) (by
    change t.left.resLE U V hVU ≫ (U.ι ≫ Z.hom) = V.ι ≫ T.hom
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, t.w])
  have he : j ≫ t = s ≫ k := by
    apply Over.OverMorphism.ext
    exact (Scheme.Hom.resLE_comp_ι t.left hVU).symm
  letI : IsAffine ZU.left := hU
  letI : IsAffine TV.left := hV
  let E := SheafOfModules.evaluation TV.left.ringCatSheaf (op ⊤)
  letI := openRestrictionComparison_isIso k M
  let N := (Modules.pullback (ofOverMap k)).obj M
  letI := pullbackComparison_appTop_isIso_affine s N
    (Modules.pullback_quasiCoherentModuleProperty (ofOverMap k) hM)
  letI : IsIso (E.map (pullbackComparison s N)) := by
    change IsIso ((pullbackComparison s N).val.app (op ⊤))
    infer_instance
  have ht := congrArg E.map (pullbackComparison_target_open s k M)
  simp only [Functor.map_comp] at ht
  have hc : IsIso ((pullbackComparison (s ≫ k) M).val.app (op ⊤)) := by
    change IsIso (E.map (pullbackComparison (s ≫ k) M))
    have hi := IsIso.of_isIso_fac_left ht.symm
    simpa only [isIso_comp_left_iff] using hi
  have hc' : IsIso ((pullbackComparison (j ≫ t) M).val.app (op ⊤)) := by
    rw [he]
    exact hc
  letI : IsIso (E.map (pullbackComparison (j ≫ t) M)) := by
    change IsIso ((pullbackComparison (j ≫ t) M).val.app (op ⊤))
    exact hc'
  letI := openRestrictionComparison_isIso j
    ((Modules.pullback (ofOverMap t)).obj M)
  have hs := congrArg E.map (pullbackComparison_source_open j t M)
  simp only [Functor.map_comp] at hs
  have hr : IsIso (((Scheme.Modules.restrictFunctor j.left).map
      (pullbackComparison t M)).val.app (op ⊤)) := by
    change IsIso (E.map ((Scheme.Modules.restrictFunctor j.left).map
      (pullbackComparison t M)))
    exact IsIso.of_isIso_fac_right hs
  rw [ConcreteCategory.isIso_iff_bijective] at hr ⊢
  change Function.Bijective ((pullbackComparison t M).val.app (op (V.ι ''ᵁ ⊤))).hom at hr
  change Function.Bijective ((pullbackComparison t M).val.app (op V)).hom
  exact (congrArg (fun W : T.left.Opens ↦
    Function.Bijective ((pullbackComparison t M).val.app (op W)).hom)
    V.ι_image_top).mp hr

/-- Pullback comparison is invertible on quasi-coherent input.  The map is the explicit mate
above, and invertibility follows by two-stage affine descent. -/
theorem pullbackComparison_isIso (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (hM : M.IsQuasicoherent) : IsIso (pullbackComparison t M) := by
  apply pullbackComparison_isIso_of_affine_app_over_affine t M
  intro U hU V hV hVU
  exact pullbackComparison_app_isIso_of_affine_restriction t M hM U hU V hV hVU

/-- The canonical pullback comparison as an isomorphism, using the named isomorphism proof of
the explicit mate above. -/
noncomputable def pullbackComparisonIso (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (hM : M.IsQuasicoherent) :
    (Scheme.Modules.pullback t.left).obj ((Modules.restrictToScheme Z).obj M) ≅
      (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M) := by
  letI := pullbackComparison_isIso t M hM
  exact asIso (pullbackComparison t M)

/-- The public isomorphism retains the specified mate as its forward map. -/
@[simp] theorem pullbackComparisonIso_hom (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (hM : M.IsQuasicoherent) :
    (pullbackComparisonIso t M hM).hom = pullbackComparison t M := rfl


end Modules.SchemeRestriction

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}}

/-- The explicit lift of scheme coefficients identifies with its existing lifted ringed site. -/
def schemeCoefficientLiftIso (V : Over S) :
    SheafOfModules.UniverseLift.ring (Scheme.Etale.Small.structureSheaf V.left) ≅
      (Scheme.Etale.Small.liftedRingedSite V.left).structureSheaf :=
  (fullyFaithfulSheafToPresheaf V.left.smallEtaleTopology RingCat.{u + 1}).preimageIso
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; ext x; rfl))

instance schemeEtaleComparisonLift_continuous (V : Over S) :
    (AlgebraicSpace.schemeEtaleRingedHom V).base.IsContinuous V.left.smallEtaleTopology
      (AlgebraicSpace.ofOver V).smallEtaleTopology :=
  (AlgebraicSpace.schemeEtaleToSmallEtale_isMorphismOfSites V).toIsContinuous

/-- Return to the existing canonical scheme small étale ringed site. -/
def modulesToSchemeLift (V : Over S) :
    RingedSite.ModuleCat.{u + 1} (AlgebraicSpace.commRingedSiteLift (AlgebraicSpace.ofOver V)) ⥤
      RingedSite.ModuleCat.{u + 1} (Scheme.Etale.Small.liftedRingedSite V.left) :=
  SheafOfModules.pushforward.{u + 1} (ObjectProperty.homMk
    ((schemeCoefficientLiftIso V).inv.hom ≫
      Functor.whiskerRight (AlgebraicSpace.schemeEtaleRingedHom V).structureSheafMap.hom
        SheafOfModules.UniverseLift.ringFunctor ≫
      (AlgebraicSpace.schemeEtaleRingedHom V).base.op.whiskerLeft
        (AlgebraicSpace.ModuleUniverseComparison.coefficientIso (AlgebraicSpace.ofOver V)).hom.hom))

end AlgebraicGeometry.GroupoidsOver
