module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Cartesian
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Cocontinuous.StructureIso
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Iso
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Hypercovering descent equivalence for modules

If `K` is a hypercovering of the terminal presheaf, then
`a^* : Mod(O_C) ⥤ Mod(O)` is fully faithful with essential image the cartesian
`O`-modules on `((C / K)_total, O)`, and `a_*` is a quasi-inverse.
-/

-- Local declaration justification (metaprogramming implementation): Exposed descent
-- data retain private reconstruction functions and their named Prop-valued laws.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite overTopology overSiteDiagram overSiteTotalTopology totalForget overMap
    overSitePrecoverage overMap_isContinuous overIncl)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a presheaf isomorphism commutes with transport along an endpoint square. -/
private theorem descentTransport_naturality
    {C D A : Type*} [Category C] [Category D] [Category A]
    (u : C ⥤ D) (P : Dᵒᵖ ⥤ A) {Q : Cᵒᵖ ⥤ A} (τ : u.op ⋙ P ≅ Q)
    {V W : C} {V' W' : D} (r : W ⟶ V) (r' : W' ⟶ V')
    (eV : u.obj V ≅ V') (eW : u.obj W ≅ W')
    (h : u.map r ≫ eV.hom = eW.hom ≫ r') :
    (Q.map r.op ≫ τ.inv.app (op W) ≫ P.map eW.inv.op =
      τ.inv.app (op V) ≫ P.map eV.inv.op ≫ P.map r'.op) ∧
    (P.map r'.op ≫ P.map eW.hom.op ≫ τ.hom.app (op W) =
      P.map eV.hom.op ≫ τ.hom.app (op V) ≫ Q.map r.op) := by
  have hi : eW.inv ≫ u.map r = r' ≫ eV.inv := by
    apply (cancel_mono eV.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hiP : P.map (u.map r).op ≫ P.map eW.inv.op =
      P.map eV.inv.op ≫ P.map r'.op := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg (fun a ↦ P.map a.op) hi
  have hhP : P.map r'.op ≫ P.map eW.hom.op =
      P.map eV.hom.op ≫ P.map (u.map r).op := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg (fun a ↦ P.map a.op) h.symm
  constructor
  · calc
      _ = τ.inv.app (op V) ≫ P.map (u.map r).op ≫ P.map eW.inv.op := by
        simpa only [Category.assoc, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] using
          congrArg (fun a ↦ a ≫ P.map eW.inv.op) (τ.inv.naturality r.op)
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun a ↦ τ.inv.app (op V) ≫ a) hiP
  · calc
      _ = P.map eV.hom.op ≫ P.map (u.map r).op ≫ τ.hom.app (op W) := by
        simpa only [Category.assoc] using
          congrArg (fun a ↦ a ≫ τ.hom.app (op W)) hhP
      _ = _ := by
        simpa only [Category.assoc, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] using
          congrArg (fun a ↦ P.map eV.hom.op ≫ a) (τ.hom.naturality r.op)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit preimage formula follows from a two-sided inverse of the adjunction unit. -/
private theorem descentPreimage_spec
    {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (α : L ⋙ R ⟶ 𝟭 C)
    (hα : adj.unit ≫ α = 𝟙 _ ∧ α ≫ adj.unit = 𝟙 _) :
    (∀ {F F' : C} (f : L.obj F ⟶ L.obj F'),
      L.map (adj.unit.app F ≫ R.map f ≫ α.app F') = f) ∧
    (∀ {F F' : C} (f : F ⟶ F'),
      adj.unit.app F ≫ R.map (L.map f) ≫ α.app F' = f) := by
  have hinv (F) : L.map (α.app F) = adj.counit.app (L.obj F) := by
    have h := NatTrans.congr_app hα.2 F
    change α.app F ≫ adj.unit.app F = 𝟙 _ at h
    calc
      L.map (α.app F) =
          L.map (α.app F) ≫
            (L.map (adj.unit.app F) ≫ adj.counit.app (L.obj F)) := by
        erw [adj.left_triangle_components, Category.comp_id]
      _ = adj.counit.app (L.obj F) := by
        rw [← Category.assoc, ← L.map_comp, h, L.map_id, Category.id_comp]
  constructor
  · intro F F' f
    change L.map (adj.unit.app F ≫ R.map f ≫ α.app F') = f
    rw [L.map_comp, L.map_comp, hinv]
    change L.map (adj.unit.app F) ≫ L.map (R.map f) ≫
      adj.counit.app (L.obj F') = f
    have hn := adj.counit.naturality f
    change L.map (R.map f) ≫ adj.counit.app (L.obj F') =
      adj.counit.app (L.obj F) ≫ f at hn
    erw [hn, ← Category.assoc, adj.left_triangle_components,
      Category.id_comp]
  · intro F F' f
    have h := NatTrans.congr_app hα.1 F'
    change adj.unit.app F' ≫ α.app F' = 𝟙 _ at h
    change adj.unit.app F ≫ R.map (L.map f) ≫ α.app F' = f
    have hn := adj.unit.naturality f
    change f ≫ adj.unit.app F' = adj.unit.app F ≫ R.map (L.map f) at hn
    erw [← Category.assoc, ← hn, Category.assoc, h, Category.comp_id]

variable {X : RingedSite.{u, v, w}}
variable [h_eq : HasEqualizers X.carrier] [h_pb : HasPullbacks X.carrier]
include h_eq h_pb
variable (K : HypercoveringOf.Terminal.{ι} X.siteTopology)
variable [UnivLE.{max ι u v, w}]
variable [HasSheafify (overSiteTotalTopology X.siteTopology K.simplicial) (Type w)]
variable [HasWeakSheafify (overSiteTotalTopology X.siteTopology K.simplicial) (Type w)]
variable [∀ n : SimplexCategory,
    HasSheafify (overTopology X.siteTopology (K.simplicial.obj (op n))) (Type w)]
variable [∀ n : SimplexCategory,
    HasWeakSheafify (overTopology X.siteTopology (K.simplicial.obj (op n))) (Type w)]
variable [∀ P : (Grothendieck (overSiteDiagram K.simplicial))ᵒᵖ ⥤ Type w,
    (totalForget K.simplicial).op.HasPointwiseRightKanExtension P]
variable [∀ n : SimplexCategory, ∀ P : (OverSite (K.simplicial.obj (op n)))ᵒᵖ ⥤ Type w,
    (Grothendieck.ι (overSiteDiagram K.simplicial) (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ {m n : SimplexCategory} (φ : m ⟶ n),
    ∀ P : (OverSite (K.simplicial.obj (op n)))ᵒᵖ ⥤ Type w,
      (overMap (K.simplicial.map φ.op)).op.HasPointwiseRightKanExtension P]
variable [(overSiteTotalTopology X.siteTopology K.simplicial).HasSheafCompose
    (CategoryTheory.forget RingCat.{w})]
variable [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ n : SimplexCategory,
    (overTopology X.siteTopology (K.simplicial.obj (op n))).HasSheafCompose
      (CategoryTheory.forget RingCat.{w})]
variable [(SheafOfModules.restrictScalars.{w}
    (toAmbient K.simplicial).structureMap).IsRightAdjoint]
variable [∀ n : SimplexCategory,
    (SheafOfModules.restrictScalars.{w}
      (stageIncl K.simplicial n).structureMap).IsRightAdjoint]
variable [∀ {m n : SimplexCategory} (φ : m ⟶ n),
    (SheafOfModules.restrictScalars.{w}
      (stageMap K.simplicial φ).structureMap).IsRightAdjoint]

/-- The adjunction `a^* ⊣ a_*` of module inverse and direct image along the ringed
augmentation of a hypercovering. -/
def moduleAdjunction :
    modulePullback K.simplicial ⊣ modulePushforward K.simplicial :=
  (toAmbient K.simplicial).moduleAdjunction

/-- `moduleAdjunction` is the ringed-topos module adjunction of `toAmbient`. -/
theorem moduleAdjunction_eq :
    moduleAdjunction K = (toAmbient K.simplicial).moduleAdjunction :=
  rfl

/-- Degree-zero projections along the zero-map cover give local inverse-unit functions. -/
private def descentUnitInvFamily (F : SheafOfModules.{w} X.structureSheaf) (U : X.carrier)
    (I : GrothendieckTopology.Cover.Arrow (⟨Presheaf.imageSieve K.zeroMap
      (PUnit.unit : (Presheaf.terminal X.carrier).obj (op U)),
      K.zero_locallySurjective.imageSieve_mem _⟩ : X.siteTopology.Cover U)) :
    ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj
      ((modulePushforward K.simplicial).obj ((modulePullback K.simplicial).obj F))).obj.obj
        (op U) ⟶
      ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F).obj.obj (op I.Y) :=
  let q := (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op I.Y)
    (Presheaf.localPreimage K.zeroMap PUnit.unit I.f I.hf)
  let Z : Grothendieck (overSiteDiagram K.simplicial) :=
    ⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk q.2⟩⟩
  let f := toAmbient K.simplicial
  let H := (Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj
    ((modulePullback K.simplicial).obj F)
  let R := (totalForget K.simplicial).op
  let e := @Cocontinuous.structureMapIso (site K.simplicial) X
    (totalForget K.simplicial) (totalForget_isCocontinuous_site K.simplicial)
    inferInstance inferInstance inferInstance inferInstance (Iso.refl _)
  let N := (f.toTopos.moduleInverseImage X.structureSheaf).obj F
  let c := ((Sheaf.InternalModule.ToInternal.underlying
      (f.toTopos.ringInverseImage.obj X.structureSheaf)).mapIso
        (SheafOfModules.ChangeOfRings.extendRestrictUnitIso e N)).symm ≪≫
    (f.toTopos.moduleInverseImageForgetIso X.structureSheaf).app F ≪≫
    (fullyFaithfulSheafToPresheaf
      (overSiteTotalTopology X.siteTopology K.simplicial) (Type w)).preimageIso
        (X := f.toTopos.inverseImage.obj
          ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F))
        (Y := ((totalForget K.simplicial).sheafPushforwardContinuous (Type w)
          (overSiteTotalTopology X.siteTopology K.simplicial) X.siteTopology).obj
            ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F))
        (isoSheafify (overSiteTotalTopology X.siteTopology K.simplicial)
          ((totalForget K.simplicial).op_comp_isSheaf
            (overSiteTotalTopology X.siteTopology K.simplicial) X.siteTopology
            ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F))).symm
  ((ToposHom.ModulePushforward.forgetIso f).hom.app
      ((modulePullback K.simplicial).obj F)).hom.app (op U) ≫
    ((RightExtension.mk _ (R.ranCounit.app H.obj)).coneAt (op U)).π.app
      (StructuredArrow.mk (Y := op Z) I.f.op) ≫ c.hom.hom.app (op Z)

/-- The degree-zero projection functions agree on every overlap of the zero-map cover. -/
private theorem descentUnitInvFamily_compatible
    (F : SheafOfModules.{w} X.structureSheaf) (U : X.carrier) :
    ∀ ⦃I₁ I₂ : GrothendieckTopology.Cover.Arrow (⟨Presheaf.imageSieve K.zeroMap
        (PUnit.unit : (Presheaf.terminal X.carrier).obj (op U)),
        K.zero_locallySurjective.imageSieve_mem _⟩ : X.siteTopology.Cover U)⦄
      (r : I₁.Relation I₂),
      descentUnitInvFamily K F U I₁ ≫
          ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F).obj.map r.g₁.op =
        descentUnitInvFamily K F U I₂ ≫
          ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F).obj.map r.g₂.op := sorry

/-- Amalgamation of the zero-map projection family reconstructs a section on the base site. -/
private def descentUnitInvSection (F : SheafOfModules.{w} X.structureSheaf)
    (U : X.carrierᵒᵖ) :
    ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj
      ((modulePushforward K.simplicial).obj ((modulePullback K.simplicial).obj F))).obj.obj U ⟶
        ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F).obj.obj U :=
  ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F).property.amalgamate
    ⟨Presheaf.imageSieve K.zeroMap
      (PUnit.unit : (Presheaf.terminal X.carrier).obj U),
      K.zero_locallySurjective.imageSieve_mem _⟩
    (descentUnitInvFamily K F U.unop) (descentUnitInvFamily_compatible K F U.unop)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse-unit section functions commute with restriction on the base site. -/
private theorem descentUnitInvSection_naturality
    (F : SheafOfModules.{w} X.structureSheaf) {U V : X.carrierᵒᵖ} (f : U ⟶ V) :
    ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj
        ((modulePushforward K.simplicial).obj ((modulePullback K.simplicial).obj F))).obj.map f ≫
      descentUnitInvSection K F V =
    descentUnitInvSection K F U ≫
      ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F).obj.map f := by
  let P := (Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F
  let S : ∀ W : X.carrier, X.siteTopology.Cover W := fun W ↦
    ⟨Presheaf.imageSieve K.zeroMap
      (PUnit.unit : (Presheaf.terminal X.carrier).obj (op W)),
      K.zero_locallySurjective.imageSieve_mem _⟩
  apply P.property.hom_ext (S V.unop)
  intro I
  -- Terminal restriction leaves the preimage predicate at I.Y unchanged.
  let I' : (S U.unop).Arrow := ⟨I.Y, I.f ≫ f.unop, I.hf⟩
  change (_ ≫ P.property.amalgamate _ _ _) ≫ P.obj.map I.f.op = _
  rw [Category.assoc, Presheaf.IsSheaf.amalgamate_map]
  rw [Category.assoc, ← P.obj.map_comp]
  change _ = P.property.amalgamate _ _ _ ≫ P.obj.map I'.f.op
  rw [Presheaf.IsSheaf.amalgamate_map]
  let d := ((ToposHom.ModulePushforward.forgetIso (toAmbient K.simplicial)).hom.app
    ((modulePullback K.simplicial).obj F)).hom
  dsimp only [descentUnitInvFamily, RightExtension.coneAt]
  rw [← Category.assoc]
  erw [d.naturality f]
  rw [Category.assoc]
  congr 1
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc]
  rfl

/-- The glued inverse-unit functions form a morphism of underlying sheaves. -/
private def descentUnitInvUnderlyingApp (F : SheafOfModules.{w} X.structureSheaf) :
    (Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj
      ((modulePushforward K.simplicial).obj ((modulePullback K.simplicial).obj F)) ⟶
        (Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj F :=
  ObjectProperty.homMk
    { app := descentUnitInvSection K F
      naturality := fun _ _ f ↦ descentUnitInvSection_naturality K F f }

/-- The glued inverse-unit morphism preserves addition and scalar multiplication. -/
private theorem descentUnitInvApp_linear (F : SheafOfModules.{w} X.structureSheaf) :
    let R := X.structureSheaf
    let M := (modulePushforward K.simplicial).obj ((modulePullback K.simplicial).obj F)
    let α := descentUnitInvUnderlyingApp K F
    (∀ U (x y : M.val.obj U),
      Sheaf.InternalModule.underlyingApp R α U (x + y) =
        Sheaf.InternalModule.underlyingApp R α U x +
          Sheaf.InternalModule.underlyingApp R α U y) ∧
    (∀ U (r : R.obj.obj U) (x : M.val.obj U),
      Sheaf.InternalModule.underlyingApp R α U (r • x) =
        r • Sheaf.InternalModule.underlyingApp R α U x) := sorry

/-- The glued inverse-unit morphism with its module structure retained. -/
private def descentUnitInvApp (F : SheafOfModules.{w} X.structureSheaf) :
    (modulePushforward K.simplicial).obj ((modulePullback K.simplicial).obj F) ⟶ F :=
  Sheaf.InternalModule.homOfUnderlying X.structureSheaf (descentUnitInvUnderlyingApp K F)
    (descentUnitInvApp_linear K F).1 (descentUnitInvApp_linear K F).2

/-- Reconstructed inverse-unit components are natural in module morphisms. -/
private theorem descentUnitInv_naturality {F F' : SheafOfModules.{w} X.structureSheaf}
    (f : F ⟶ F') :
    (modulePushforward K.simplicial).map ((modulePullback K.simplicial).map f) ≫
        descentUnitInvApp K F' = descentUnitInvApp K F ≫ f := sorry

/-- The gluing inverse to the augmentation unit is a natural transformation of module functors. -/
@[no_expose] def descentUnitInv :
    modulePullback K.simplicial ⋙ modulePushforward K.simplicial ⟶
      𝟭 (SheafOfModules.{w} X.structureSheaf) where
  app := descentUnitInvApp K
  naturality := fun _ _ f ↦ descentUnitInv_naturality K f

/-- The reconstructed inverse unit and the actual adjunction unit satisfy both inverse laws. -/
theorem descentUnitInv_spec :
    (moduleAdjunction K).unit ≫ descentUnitInv K = 𝟙 _ ∧
      descentUnitInv K ≫ (moduleAdjunction K).unit = 𝟙 _ := sorry

/-- A local degree-one lift has concrete summand coordinates in its semi-representable family. -/
private def descentCounitLocalPreimage {U : X.carrier}
    (t : (pullback K.zeroMap K.zeroMap).obj (op U)) {V : X.carrier} (f : V ⟶ U)
    (hf : Presheaf.imageSieve K.oneMap t f) :
    Σ i : (K.simplicial.obj (op ⦋1⦌)).I, V ⟶ (K.simplicial.obj (op ⦋1⦌)).obj i :=
  (K.simplicial.obj (op ⦋1⦌)).toPresheafObjEquiv (op V)
    (Presheaf.localPreimage K.oneMap t f hf)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The first endpoint of a local matching lift has the coordinates of the
restricted first matching projection. -/
private theorem descentCounitLocalPreimage_fst {U : X.carrier}
    (t : (pullback K.zeroMap K.zeroMap).obj (op U)) {V : X.carrier} (f : V ⟶ U)
    (hf : Presheaf.imageSieve K.oneMap t f) :
    let q := descentCounitLocalPreimage K t f hf
    (⟨(K.simplicial.δ 0).f q.1, q.2 ≫ (K.simplicial.δ 0).φ q.1⟩ :
      Σ i : (K.simplicial.obj (op ⦋0⦌)).I, V ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) =
      (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op V)
        (((hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌)).map f.op
          ((pullback.fst K.zeroMap K.zeroMap).app (op U) t)) := by
  let z := Presheaf.localPreimage K.oneMap t f hf
  let E := (K.simplicial.obj (op ⦋1⦌)).toPresheafObjEquiv (op V)
  have hz : (K.simplicial.obj (op ⦋1⦌)).toPresheafObjMk (op V)
      (E z).1 (E z).2 = z := by
    rw [← FormalCoproduct.toPresheafObjEquiv_symm_sigma]
    exact E.symm_apply_apply z
  have h := congrArg ((pullback.fst K.zeroMap K.zeroMap).app (op V))
    (Presheaf.app_localPreimage K.oneMap t f hf)
  have hface : (FormalCoproduct.toPresheaf.map (K.simplicial.δ 0)).app (op V) z =
      ((hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌)).map f.op
        ((pullback.fst K.zeroMap K.zeroMap).app (op U) t) := by
    have hp : K.oneMap ≫ pullback.fst K.zeroMap K.zeroMap =
        FormalCoproduct.toPresheaf.map (K.simplicial.δ 0) :=
      K.augmentedPresheaf.oneMap_fst
    simp only [← NatTrans.comp_app_apply, hp, NatTrans.naturality_apply] at h
    convert h using 1 <;> rfl
  have he := congrArg ((K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op V)) hface
  rw [← hz, FormalCoproduct.toPresheaf_map_objMk,
    FormalCoproduct.toPresheafObjEquiv_ι] at he
  exact he

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The second endpoint of a local matching lift has the coordinates of the
restricted second matching projection. -/
private theorem descentCounitLocalPreimage_snd {U : X.carrier}
    (t : (pullback K.zeroMap K.zeroMap).obj (op U)) {V : X.carrier} (f : V ⟶ U)
    (hf : Presheaf.imageSieve K.oneMap t f) :
    let q := descentCounitLocalPreimage K t f hf
    (⟨(K.simplicial.δ 1).f q.1, q.2 ≫ (K.simplicial.δ 1).φ q.1⟩ :
      Σ i : (K.simplicial.obj (op ⦋0⦌)).I, V ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) =
      (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op V)
        (((hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌)).map f.op
          ((pullback.snd K.zeroMap K.zeroMap).app (op U) t)) := by
  let z := Presheaf.localPreimage K.oneMap t f hf
  let E := (K.simplicial.obj (op ⦋1⦌)).toPresheafObjEquiv (op V)
  have hz : (K.simplicial.obj (op ⦋1⦌)).toPresheafObjMk (op V)
      (E z).1 (E z).2 = z := by
    rw [← FormalCoproduct.toPresheafObjEquiv_symm_sigma]
    exact E.symm_apply_apply z
  have h := congrArg ((pullback.snd K.zeroMap K.zeroMap).app (op V))
    (Presheaf.app_localPreimage K.oneMap t f hf)
  have hface : (FormalCoproduct.toPresheaf.map (K.simplicial.δ 1)).app (op V) z =
      ((hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌)).map f.op
        ((pullback.snd K.zeroMap K.zeroMap).app (op U) t) := by
    have hp : K.oneMap ≫ pullback.snd K.zeroMap K.zeroMap =
        FormalCoproduct.toPresheaf.map (K.simplicial.δ 1) :=
      K.augmentedPresheaf.oneMap_snd
    simp only [← NatTrans.comp_app_apply, hp, NatTrans.naturality_apply] at h
    convert h using 1 <;> rfl
  have he := congrArg ((K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op V)) hface
  rw [← hz, FormalCoproduct.toPresheaf_map_objMk,
    FormalCoproduct.toPresheafObjEquiv_ι] at he
  exact he

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit h_eq h_pb in
/-- Restriction in the presheaf of a family precomposes the arrow in its coordinates. -/
private theorem descentCounitCoordinates_restrict (D : FormalCoproduct.{ι} X.carrier)
    {U V : X.carrier} (f : V ⟶ U) (i : D.I) (g : U ⟶ D.obj i) :
    D.toPresheafObjEquiv (op V)
      ((FormalCoproduct.toPresheaf.obj D).map f.op (D.toPresheafObjMk (op U) i g)) =
        ⟨i, f ≫ g⟩ := by
  have h := congrArg (fun a : ULift.{ι} (U ⟶ D.obj i) ⟶
      (FormalCoproduct.toPresheaf.obj D).obj (op V) ↦ a (ULift.up g))
    ((Sigma.ι (fun j : D.I ↦ uliftYoneda.{ι}.obj (D.obj j)) i).naturality f.op)
  change D.toPresheafObjMk (op V) i (f ≫ g) =
    (FormalCoproduct.toPresheaf.obj D).map f.op (D.toPresheafObjMk (op U) i g) at h
  rw [← h, FormalCoproduct.toPresheafObjEquiv_ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The `δ 0` endpoint of a restricted fixed matching lift is the prescribed
slice object over its first vertex, including the component and structure arrow. -/
private theorem descentCounitLocalPreimage_fst_obj {U : X.carrier}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : X.carrier} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : X.carrier} (r : W ⟶ V),
    let q := descentCounitLocalPreimage K t f hf
    (overMap (K.simplicial.δ 0)).obj ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ =
      (⟨x.1, CategoryTheory.Over.mk ((r ≫ f) ≫ x.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋0⦌))) := by
  dsimp only
  intro V f hf W r
  let D := K.simplicial.obj (op ⦋0⦌)
  let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
    ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
      ⟨⟨D.toPresheafObjMk (op U) x.1 x.2, D.toPresheafObjMk (op U) y.1 y.2⟩,
        @Subsingleton.elim PUnit inferInstance _ _⟩)
  let q := descentCounitLocalPreimage K t f hf
  have hp : (pullback.fst K.zeroMap K.zeroMap).app (op U) t =
      D.toPresheafObjMk (op U) x.1 x.2 := by
    change (((Types.pullbackIsoPullback (K.zeroMap.app (op U))
      (K.zeroMap.app (op U))).inv ≫ (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv ≫
        (pullback.fst K.zeroMap K.zeroMap).app (op U)) _) = _
    rw [pullbackObjIso_inv_comp_fst, Types.pullbackIsoPullback_inv_fst]
    rfl
  have h := descentCounitLocalPreimage_fst K t f hf
  change (⟨(K.simplicial.δ 0).f q.1, q.2 ≫ (K.simplicial.δ 0).φ q.1⟩ :
    Σ i : D.I, V ⟶ D.obj i) = _ at h
  rw [hp] at h
  dsimp only [hypercoveringPresheaf, Functor.comp_obj] at h
  erw [descentCounitCoordinates_restrict] at h
  have he := congrArg (fun a : Σ i : D.I, V ⟶ D.obj i ↦
    (⟨a.1, CategoryTheory.Over.mk (r ≫ a.2)⟩ : OverSite D)) h
  change (⟨(K.simplicial.δ 0).f q.1,
    CategoryTheory.Over.mk ((r ≫ q.2) ≫ (K.simplicial.δ 0).φ q.1)⟩ : OverSite D) = _
  simpa only [Category.assoc] using he

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The `δ 1` endpoint of a restricted fixed matching lift is the prescribed
slice object over its second vertex, including the component and structure arrow. -/
private theorem descentCounitLocalPreimage_snd_obj {U : X.carrier}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : X.carrier} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : X.carrier} (r : W ⟶ V),
    let q := descentCounitLocalPreimage K t f hf
    (overMap (K.simplicial.δ 1)).obj ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ =
      (⟨y.1, CategoryTheory.Over.mk ((r ≫ f) ≫ y.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋0⦌))) := by
  dsimp only
  intro V f hf W r
  let D := K.simplicial.obj (op ⦋0⦌)
  let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
    ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
      ⟨⟨D.toPresheafObjMk (op U) x.1 x.2, D.toPresheafObjMk (op U) y.1 y.2⟩,
        @Subsingleton.elim PUnit inferInstance _ _⟩)
  let q := descentCounitLocalPreimage K t f hf
  have hp : (pullback.snd K.zeroMap K.zeroMap).app (op U) t =
      D.toPresheafObjMk (op U) y.1 y.2 := by
    change (((Types.pullbackIsoPullback (K.zeroMap.app (op U))
      (K.zeroMap.app (op U))).inv ≫ (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv ≫
        (pullback.snd K.zeroMap K.zeroMap).app (op U)) _) = _
    rw [pullbackObjIso_inv_comp_snd, Types.pullbackIsoPullback_inv_snd]
    rfl
  have h := descentCounitLocalPreimage_snd K t f hf
  change (⟨(K.simplicial.δ 1).f q.1, q.2 ≫ (K.simplicial.δ 1).φ q.1⟩ :
    Σ i : D.I, V ⟶ D.obj i) = _ at h
  rw [hp] at h
  dsimp only [hypercoveringPresheaf, Functor.comp_obj] at h
  erw [descentCounitCoordinates_restrict] at h
  have he := congrArg (fun a : Σ i : D.I, V ⟶ D.obj i ↦
    (⟨a.1, CategoryTheory.Over.mk (r ≫ a.2)⟩ : OverSite D)) h
  change (⟨(K.simplicial.δ 1).f q.1,
    CategoryTheory.Over.mk ((r ≫ q.2) ≫ (K.simplicial.δ 1).φ q.1)⟩ : OverSite D) = _
  simpa only [Category.assoc] using he

/-- Equality of dependent endpoint objects gives their canonical transport isomorphism. -/
private def descentCounitEndpointIso {U : X.carrier}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : X.carrier} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : X.carrier} (r : W ⟶ V),
    let q := descentCounitLocalPreimage K t f hf
    ∀ b : Fin 2,
    (overMap (K.simplicial.δ b)).obj ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ ≅
      (⟨(if b = 0 then x else y).1,
        CategoryTheory.Over.mk ((r ≫ f) ≫ (if b = 0 then x else y).2)⟩ :
          OverSite (K.simplicial.obj (op ⦋0⦌))) :=
  fun {_} f hf {_} r b ↦ match b with
  | 0 => eqToIso (descentCounitLocalPreimage_fst_obj K x y f hf r)
  | 1 => eqToIso (descentCounitLocalPreimage_snd_obj K x y f hf r)

/-- Restricting a fixed matching lift commutes with its endpoint transport isomorphism. -/
private theorem descentCounitEndpointIso_restrict {U : X.carrier}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : X.carrier} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : X.carrier} (r : W ⟶ V),
    let q := descentCounitLocalPreimage K t f hf
    ∀ (b : Fin 2) {T : X.carrier} (s : T ⟶ W),
    let e := if b = 0 then x else y
    let qr : (⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋1⦌))) ⟶
          ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s (Category.assoc s r q.2).symm)
    let pr : (⟨e.1, CategoryTheory.Over.mk (((s ≫ r) ≫ f) ≫ e.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋0⦌))) ⟶
          ⟨e.1, CategoryTheory.Over.mk ((r ≫ f) ≫ e.2)⟩ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s
        ((Category.assoc s (r ≫ f) e.2).symm.trans
          (congrArg (fun a ↦ a ≫ e.2) (Category.assoc s r f).symm)))
    (overMap (K.simplicial.δ b)).map qr ≫ (descentCounitEndpointIso K x y f hf r b).hom =
      (descentCounitEndpointIso K x y f hf (s ≫ r) b).hom ≫ pr := by
  dsimp only
  intro V f hf W r b T s
  let D := K.simplicial.obj (op ⦋0⦌)
  let F := SemiRepresentableFamily.forget D
  letI : F.Faithful :=
    { map_injective := by
        rintro ⟨i, A⟩ B ⟨a⟩ ⟨b⟩ h
        congr 1
        exact CategoryTheory.Over.OverMorphism.ext h }
  have he : F.map (descentCounitEndpointIso K x y f hf r b).hom = 𝟙 W := by
    fin_cases b <;>
      simp [descentCounitEndpointIso, F, D, eqToHom_map] <;> rfl
  have he' : F.map (descentCounitEndpointIso K x y f hf (s ≫ r) b).hom = 𝟙 T := by
    fin_cases b <;>
      simp [descentCounitEndpointIso, F, D, eqToHom_map] <;> rfl
  apply F.map_injective
  rw [F.map_comp, F.map_comp, he, he']
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The fixed module component comparison, shared with the general transition theorem. -/
private abbrev descentCounitComponentIso (F : SheafOfModules.{w} (ringSheaf K.simplicial))
    (n : SimplexCategory) :=
  moduleComponentUnderlyingIso K.simplicial F n

/-- The fixed pullback comparison, shared with the general transition theorem. -/
private abbrev descentCounitPullbackIso {m n : SimplexCategory} (φ : m ⟶ n)
    (M : SheafOfModules.{w} (AtSR.ringSheaf (K.simplicial.obj (op m)))) :=
  modulePullbackUnderlyingIso K.simplicial φ M

/-- Transport the module transition isomorphism supplied by cartesianness to
underlying presheaves. Its inverse uses `G.property`, without extracting an
inverse from the admitted `isCartesian_iff_underlying` bridge. -/
private def descentCounitRawIso (G : Cartesian K.simplicial)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (overMap (K.simplicial.map φ.op)).op ⋙
        ((typeComponent K.simplicial m).obj
          ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj
            G.obj)).obj ≅
      ((typeComponent K.simplicial n).obj
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj
          G.obj)).obj :=
  letI : IsCartesian K.simplicial G.obj := G.property
  let u := (overMap (K.simplicial.map φ.op)).sheafPushforwardContinuous (Type w)
    (overTopology X.siteTopology (K.simplicial.obj (op n)))
    (overTopology X.siteTopology (K.simplicial.obj (op m)))
  (sheafToPresheaf (overTopology X.siteTopology (K.simplicial.obj (op n)))
    (Type w)).mapIso
    (u.mapIso (descentCounitComponentIso K G.obj m).symm ≪≫
      (descentCounitPullbackIso K φ ((moduleComponent K.simplicial m).obj G.obj)).symm ≪≫
      (Sheaf.InternalModule.ToInternal.underlying
        (AtSR.ringSheaf (K.simplicial.obj (op n)))).mapIso
          (transitionIso K.simplicial G.obj φ) ≪≫
      descentCounitComponentIso K G.obj n)

/-- The complete component, pullback, and change-of-rings composite has the
specified forward presheaf transition. -/
private theorem descentCounitRawIso_hom (G : Cartesian K.simplicial)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (descentCounitRawIso K G φ).hom =
      Grothendieck.Sheaf.transitionDirect (overSiteDiagram K.simplicial)
        (overSitePrecoverage X.siteTopology K.simplicial) (Type w) φ
          ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj) := by
  letI : IsCartesian K.simplicial G.obj := G.property
  convert moduleTransition_underlying_transitionDirect K.simplicial φ G.obj using 1 <;>
    simp only [descentCounitRawIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, transitionIso_hom] <;> rfl

/-- The same forward comparison is the actual sheafification mate of
`sheafTransition`, including the sheafification unit. -/
private theorem descentCounitRawIso_hom_sheafTransition (G : Cartesian K.simplicial)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    let H := (Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj
    (descentCounitRawIso K G φ).hom =
      toSheafify (overSitePrecoverage X.siteTopology K.simplicial (op n)).toGrothendieck
        ((overMap (K.simplicial.map φ.op)).op ⋙ ((typeComponent K.simplicial m).obj H).obj) ≫
      (Grothendieck.Sheaf.sheafTransition (overSiteDiagram K.simplicial)
        (overSitePrecoverage X.siteTopology K.simplicial) (Type w) φ H).hom := by
  dsimp only
  rw [descentCounitRawIso_hom]
  exact (Grothendieck.Sheaf.sheafTransition_homEquiv (overSiteDiagram K.simplicial)
    (overSitePrecoverage X.siteTopology K.simplicial) (Type w) φ _).symm

/-- The canonical sheafification unit on the continuously restricted component. -/
private def descentCounitSheafificationIso
    (H : Sheaf (overSiteTotalTopology X.siteTopology K.simplicial) (Type w))
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (overMap (K.simplicial.map φ.op)).op ⋙ ((typeComponent K.simplicial m).obj H).obj ≅
      ((Grothendieck.Sheaf.sheafInverseImage (overSiteDiagram K.simplicial)
        (overSitePrecoverage X.siteTopology K.simplicial) (Type w) φ).obj
          ((Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
            (overSitePrecoverage X.siteTopology K.simplicial) (Type w) m).obj H)).obj :=
  let Jₘ := (overSitePrecoverage X.siteTopology K.simplicial (op m)).toGrothendieck
  let Jₙ := (overSitePrecoverage X.siteTopology K.simplicial (op n)).toGrothendieck
  let u := overMap (K.simplicial.map φ.op)
  let topEq := fun n : SimplexCategory ↦
    (Coverage.toGrothendieck_toPrecoverage (overTopology X.siteTopology
      (K.simplicial.obj (op n))).toCoverage).trans
      ((Coverage.gi _).l_u_eq (overTopology X.siteTopology (K.simplicial.obj (op n))))
  let hcont : u.IsContinuous Jₙ Jₘ :=
    Eq.mpr (congrArg₂ (fun Tₙ Tₘ ↦ u.IsContinuous Tₙ Tₘ) (topEq n) (topEq m))
      (overMap_isContinuous X.siteTopology (K.simplicial.map φ.op))
  let Hₘ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
    (overSitePrecoverage X.siteTopology K.simplicial) (Type w) m).obj H
  let hP := @Functor.op_comp_isSheaf _ _ _ _ u (Type w) _ Jₙ Jₘ hcont Hₘ
  { hom := toSheafify Jₙ _
    inv := sheafifyLift Jₙ (𝟙 _) hP
    hom_inv_id := toSheafify_sheafifyLift Jₙ (𝟙 _) hP
    inv_hom_id := sheafifyLift_id_toSheafify (J := Jₙ) hP }

/-- The sheaf comparison with the actual inverse transported from the given
cartesian module transition, through the fixed sheafification unit. -/
private def descentCounitSheafIso (G : Cartesian K.simplicial)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (Grothendieck.Sheaf.sheafInverseImage (overSiteDiagram K.simplicial)
      (overSitePrecoverage X.siteTopology K.simplicial) (Type w) φ).obj
        ((Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
          (overSitePrecoverage X.siteTopology K.simplicial) (Type w) m).obj
            ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)) ≅
      (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
        (overSitePrecoverage X.siteTopology K.simplicial) (Type w) n).obj
          ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj) :=
  (fullyFaithfulSheafToPresheaf
      (overSitePrecoverage X.siteTopology K.simplicial (op n)).toGrothendieck
      (Type w)).preimageIso
    ((descentCounitSheafificationIso K
      ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj) φ).symm ≪≫
      descentCounitRawIso K G φ)

/-- Sheafification followed by the transported sheaf comparison is the original
raw isomorphism, in both directions. -/
private theorem descentCounitRawIso_eq (G : Cartesian K.simplicial)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    descentCounitSheafificationIso K
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj) φ ≪≫
      (sheafToPresheaf
        (overSitePrecoverage X.siteTopology K.simplicial (op n)).toGrothendieck
        (Type w)).mapIso (descentCounitSheafIso K G φ) =
      descentCounitRawIso K G φ := by
  apply Iso.ext
  simp [descentCounitSheafIso, Category.assoc]
  erw [Iso.hom_inv_id_assoc]

/-- The forward map of the transported sheaf isomorphism is precisely the
specified sheaf transition; its inverse is therefore its unique inverse. -/
private theorem descentCounitSheafIso_hom (G : Cartesian K.simplicial)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (descentCounitSheafIso K G φ).hom =
      Grothendieck.Sheaf.sheafTransition (overSiteDiagram K.simplicial)
        (overSitePrecoverage X.siteTopology K.simplicial) (Type w) φ
          ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj) := by
  apply (fullyFaithfulSheafToPresheaf
    (overSitePrecoverage X.siteTopology K.simplicial (op n)).toGrothendieck
    (Type w)).map_injective
  apply (cancel_epi (descentCounitSheafificationIso K
    ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj) φ).hom).mp
  have h := congrArg Iso.hom (descentCounitRawIso_eq K G φ)
  exact h.trans (descentCounitRawIso_hom_sheafTransition K G φ)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluated Cartesian transitions and their inverses commute with fixed-lift endpoint
transport and restriction, through the canonical sheafification comparison. -/
private theorem descentCounitEndpointIso_transition
    (G : Cartesian K.simplicial) {U : X.carrier}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : X.carrier} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : X.carrier} (r : W ⟶ V),
    let q := descentCounitLocalPreimage K t f hf
    ∀ (b : Fin 2) {T : X.carrier} (s : T ⟶ W),
    let e := if b = 0 then x else y
    let qr : (⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋1⦌))) ⟶
          ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s (Category.assoc s r q.2).symm)
    let pr : (⟨e.1, CategoryTheory.Over.mk (((s ≫ r) ≫ f) ≫ e.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋0⦌))) ⟶
          ⟨e.1, CategoryTheory.Over.mk ((r ≫ f) ≫ e.2)⟩ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s
        ((Category.assoc s (r ≫ f) e.2).symm.trans
          (congrArg (fun a ↦ a ≫ e.2) (Category.assoc s r f).symm)))
    let J₁ := (overSitePrecoverage X.siteTopology K.simplicial (op ⦋1⦌)).toGrothendieck
    let u := overMap (K.simplicial.δ b)
    let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage X.siteTopology K.simplicial) (Type w) ⦋0⦌).obj
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
    let G₁ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage X.siteTopology K.simplicial) (Type w) ⦋1⦌).obj
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
    let c := descentCounitSheafificationIso K
      ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
      (SimplexCategory.δ b)
    let τ := descentCounitSheafIso K G (SimplexCategory.δ b)
    let Q : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
      ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩
    let Q' : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
      ⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩
    let eV := descentCounitEndpointIso K x y f hf r b
    let eW := descentCounitEndpointIso K x y f hf (s ≫ r) b
    (G₁.obj.map qr.op ≫ τ.inv.hom.app (op Q') ≫ c.inv.app (op Q') ≫
        G₀.obj.map eW.inv.op =
      τ.inv.hom.app (op Q) ≫ c.inv.app (op Q) ≫ G₀.obj.map eV.inv.op ≫
        G₀.obj.map pr.op) ∧
      (G₀.obj.map pr.op ≫ G₀.obj.map eW.hom.op ≫ c.hom.app (op Q') ≫
          (Grothendieck.Sheaf.sheafTransition (overSiteDiagram K.simplicial)
            (overSitePrecoverage X.siteTopology K.simplicial) (Type w) (SimplexCategory.δ b)
            ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)).hom.app (op Q') =
        G₀.obj.map eV.hom.op ≫ c.hom.app (op Q) ≫ (Grothendieck.Sheaf.sheafTransition (overSiteDiagram K.simplicial)
            (overSitePrecoverage X.siteTopology K.simplicial) (Type w) (SimplexCategory.δ b)
            ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)).hom.app (op Q) ≫
          G₁.obj.map qr.op)  := by
  dsimp only
  intro V f hf W r b T s
  let q := descentCounitLocalPreimage K _ f hf
  let e := if b = 0 then x else y
  let qr : (⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩ :
      OverSite (K.simplicial.obj (op ⦋1⦌))) ⟶
        ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ :=
    Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s (Category.assoc s r q.2).symm)
  let pr : (⟨e.1, CategoryTheory.Over.mk (((s ≫ r) ≫ f) ≫ e.2)⟩ :
      OverSite (K.simplicial.obj (op ⦋0⦌))) ⟶
        ⟨e.1, CategoryTheory.Over.mk ((r ≫ f) ≫ e.2)⟩ :=
    Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s
      ((Category.assoc s (r ≫ f) e.2).symm.trans
        (congrArg (fun a ↦ a ≫ e.2) (Category.assoc s r f).symm)))
  let J₁ := (overSitePrecoverage X.siteTopology K.simplicial (op ⦋1⦌)).toGrothendieck
  let u := overMap (K.simplicial.δ b)
  let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
    (overSitePrecoverage X.siteTopology K.simplicial) (Type w) ⦋0⦌).obj
      ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
  let G₁ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
    (overSitePrecoverage X.siteTopology K.simplicial) (Type w) ⦋1⦌).obj
      ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
  let c := descentCounitSheafificationIso K
    ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
    (SimplexCategory.δ b)
  let τ := descentCounitSheafIso K G (SimplexCategory.δ b)
  let Q : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
    ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩
  let Q' : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
    ⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩
  let eV := descentCounitEndpointIso K x y f hf r b
  let eW := descentCounitEndpointIso K x y f hf (s ≫ r) b
  have h := descentCounitEndpointIso_restrict K x y f hf r b s
  have hτ : c ≪≫ (sheafToPresheaf J₁ (Type w)).mapIso τ =
      descentCounitRawIso K G (SimplexCategory.δ b) :=
    descentCounitRawIso_eq K G (SimplexCategory.δ b)
  have ht := descentTransport_naturality u G₀.obj
    (descentCounitRawIso K G (SimplexCategory.δ b)) qr pr eV eW h
  rw [← hτ] at ht
  convert ht using 1 <;>
    simp only [τ, descentCounitSheafIso_hom, Iso.trans_inv, Iso.trans_hom,
      Functor.mapIso_hom, Functor.mapIso_inv, NatTrans.comp_app, Category.assoc,
      ObjectProperty.ι_obj, ObjectProperty.ι_map] <;> rfl


/-- Local degree-one lifts transfer a Cartesian section to a family over a target vertex. -/
private def descentCounitInvFamily (G : Cartesian K.simplicial)
    (Z : Grothendieck (overSiteDiagram K.simplicial))
    (Y : StructuredArrow (op ((totalForget K.simplicial).obj Z))
      (totalForget K.simplicial).op) :
    let X₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ Z.base.unop 0).op)).obj Z.fiber
    let Y₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0).op)).obj Y.right.unop.fiber
    let x : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i :=
      ⟨X₀.1, Y.hom.unop ≫ X₀.2.hom⟩
    let y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i := ⟨Y₀.1, Y₀.2.hom⟩
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op Y₀.2.left)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op Y₀.2.left))
        (K.zeroMap.app (op Y₀.2.left))).inv
          ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) x.1 x.2,
            (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) y.1 y.2⟩,
              @Subsingleton.elim PUnit inferInstance _ _⟩)
    let S : (X.siteTopology.over ((K.simplicial.obj (op ⦋0⦌)).obj Y₀.1)).Cover Y₀.2 :=
      ⟨(Sieve.overEquiv Y₀.2).symm (Presheaf.imageSieve K.oneMap t),
        X.siteTopology.overEquiv_symm_mem_over Y₀.2 _ (K.one_locallySurjective.imageSieve_mem t)⟩
    let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage X.siteTopology K.simplicial) (Type w) ⦋0⦌).obj
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
    let P := (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1).op ⋙ G₀.obj
    ∀ I : S.Arrow, ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj).obj.obj (op Z) ⟶ P.obj (op I.Y) :=
    let X₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ Z.base.unop 0).op)).obj Z.fiber
    let Y₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0).op)).obj Y.right.unop.fiber
    let x : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i :=
      ⟨X₀.1, Y.hom.unop ≫ X₀.2.hom⟩
    let y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i := ⟨Y₀.1, Y₀.2.hom⟩
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op Y₀.2.left)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op Y₀.2.left))
        (K.zeroMap.app (op Y₀.2.left))).inv
          ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) x.1 x.2,
            (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) y.1 y.2⟩,
              @Subsingleton.elim PUnit inferInstance _ _⟩)
    let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage X.siteTopology K.simplicial) (Type w) ⦋0⦌).obj
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
    fun I ↦
    let rawIso := fun {m n : SimplexCategory} (φ : m ⟶ n) ↦
      descentCounitRawIso K G φ
    let q := descentCounitLocalPreimage K t I.f.left I.hf
    let Q : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
      ⟨q.1, CategoryTheory.Over.mk (𝟙 I.Y.left ≫ q.2)⟩
    let e₀ := descentCounitEndpointIso K x y I.f.left I.hf (𝟙 I.Y.left) 0
    let e₁ := descentCounitEndpointIso K x y I.f.left I.hf (𝟙 I.Y.left) 1
    let a : (⟨x.1, CategoryTheory.Over.mk
        ((𝟙 I.Y.left ≫ I.f.left) ≫ x.2)⟩ :
          OverSite (K.simplicial.obj (op ⦋0⦌))) ⟶ X₀ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk (I.f.left ≫ Y.hom.unop)
        ((Category.assoc I.f.left Y.hom.unop X₀.2.hom).trans
          (congrArg (fun b ↦ b ≫ x.2) (Category.id_comp I.f.left).symm)))
    let eY := (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1).mapIso
      (CategoryTheory.Over.isoMk (f := CategoryTheory.Over.mk
        ((𝟙 I.Y.left ≫ I.f.left) ≫ y.2)) (g := I.Y) (Iso.refl I.Y.left)
          ((Category.id_comp I.Y.hom).trans ((CategoryTheory.Over.w I.f).symm.trans
            (congrArg (fun b ↦ b ≫ y.2) (Category.id_comp I.f.left).symm))))
    (rawIso (SimplexCategory.const ⦋0⦌ Z.base.unop 0)).inv.app (op Z.fiber) ≫
      G₀.obj.map a.op ≫ G₀.obj.map e₀.hom.op ≫
      (rawIso (SimplexCategory.δ 0)).hom.app (op Q) ≫
      (rawIso (SimplexCategory.δ 1)).inv.app (op Q) ≫
      G₀.obj.map e₁.inv.op ≫ G₀.obj.map eY.inv.op

/-- Local Cartesian transfer maps agree on all overlaps of the matching-map cover. -/
private theorem descentCounitInvFamily_compatible (G : Cartesian K.simplicial)
    (Z : Grothendieck (overSiteDiagram K.simplicial))
    (Y : StructuredArrow (op ((totalForget K.simplicial).obj Z))
      (totalForget K.simplicial).op) :
    let X₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ Z.base.unop 0).op)).obj Z.fiber
    let Y₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0).op)).obj Y.right.unop.fiber
    let x : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i :=
      ⟨X₀.1, Y.hom.unop ≫ X₀.2.hom⟩
    let y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i := ⟨Y₀.1, Y₀.2.hom⟩
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op Y₀.2.left)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op Y₀.2.left))
        (K.zeroMap.app (op Y₀.2.left))).inv
          ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) x.1 x.2,
            (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) y.1 y.2⟩,
              @Subsingleton.elim PUnit inferInstance _ _⟩)
    let S : (X.siteTopology.over ((K.simplicial.obj (op ⦋0⦌)).obj Y₀.1)).Cover Y₀.2 :=
      ⟨(Sieve.overEquiv Y₀.2).symm (Presheaf.imageSieve K.oneMap t),
        X.siteTopology.overEquiv_symm_mem_over Y₀.2 _ (K.one_locallySurjective.imageSieve_mem t)⟩
    let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage X.siteTopology K.simplicial) (Type w) ⦋0⦌).obj
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
    let P := (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1).op ⋙ G₀.obj
    ∀ ⦃I₁ I₂ : S.Arrow⦄ (r : I₁.Relation I₂),
      descentCounitInvFamily K G Z Y I₁ ≫ P.map r.g₁.op =
        descentCounitInvFamily K G Z Y I₂ ≫ P.map r.g₂.op := sorry

/-- Amalgamating the matching-cover transfers gives a right-extension cone leg. -/
private def descentCounitConeLeg (G : Cartesian K.simplicial)
    (Z : Grothendieck (overSiteDiagram K.simplicial))
    (Y : StructuredArrow (op ((totalForget K.simplicial).obj Z))
      (totalForget K.simplicial).op) :
    ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj).obj.obj
        (op Z) ⟶
      ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj).obj.obj
        Y.right :=
  let X₀ := (overMap (K.simplicial.map
    (SimplexCategory.const ⦋0⦌ Z.base.unop 0).op)).obj Z.fiber
  let Y₀ := (overMap (K.simplicial.map
    (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0).op)).obj Y.right.unop.fiber
  let x : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i :=
    ⟨X₀.1, Y.hom.unop ≫ X₀.2.hom⟩
  let y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i := ⟨Y₀.1, Y₀.2.hom⟩
  let t := (pullbackObjIso K.zeroMap K.zeroMap (op Y₀.2.left)).inv
    ((Types.pullbackIsoPullback (K.zeroMap.app (op Y₀.2.left))
      (K.zeroMap.app (op Y₀.2.left))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) y.1 y.2⟩,
            @Subsingleton.elim PUnit inferInstance _ _⟩)
  let S : (X.siteTopology.over ((K.simplicial.obj (op ⦋0⦌)).obj Y₀.1)).Cover Y₀.2 :=
    ⟨(Sieve.overEquiv Y₀.2).symm (Presheaf.imageSieve K.oneMap t),
      X.siteTopology.overEquiv_symm_mem_over Y₀.2 _ (K.one_locallySurjective.imageSieve_mem t)⟩
  let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
    (overSitePrecoverage X.siteTopology K.simplicial) (Type w) ⦋0⦌).obj
      ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj)
  let rawIso := fun {m n : SimplexCategory} (φ : m ⟶ n) ↦
    descentCounitRawIso K G φ
  let topEq := (Coverage.toGrothendieck_toPrecoverage
    (overTopology X.siteTopology (K.simplicial.obj (op ⦋0⦌))).toCoverage).trans
      ((Coverage.gi _).l_u_eq (overTopology X.siteTopology (K.simplicial.obj (op ⦋0⦌))))
  let hG₀ := Eq.mp (congrArg (fun T ↦ Presheaf.IsSheaf T G₀.obj) topEq) G₀.property
  let hP := @Functor.op_comp_isSheaf _ _ _ _
    (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1) (Type w) _
    (X.siteTopology.over ((K.simplicial.obj (op ⦋0⦌)).obj Y₀.1))
    (overTopology X.siteTopology (K.simplicial.obj (op ⦋0⦌)))
    (Sigma.incl_isContinuous (fun i ↦ X.siteTopology.over ((K.simplicial.obj (op ⦋0⦌)).obj i)) Y₀.1)
    ⟨G₀.obj, hG₀⟩
  hP.amalgamate S (descentCounitInvFamily K G Z Y)
      (descentCounitInvFamily_compatible K G Z Y) ≫
    (rawIso (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0)).hom.app
      (op Y.right.unop.fiber)

/-- The amalgamated cone legs commute with morphisms in the right-extension indexing category. -/
private theorem descentCounitCone_naturality (G : Cartesian K.simplicial)
    (Z : Grothendieck (overSiteDiagram K.simplicial))
    {Y Y' : StructuredArrow (op ((totalForget K.simplicial).obj Z))
      (totalForget K.simplicial).op} (f : Y ⟶ Y') :
    descentCounitConeLeg K G Z Y' =
      descentCounitConeLeg K G Z Y ≫
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj).obj.map
          f.right := sorry

set_option maxRecDepth 4000 in
/-- The reconstructed transfers form a cone for the pointwise right Kan extension. -/
private def descentCounitCone (G : Cartesian K.simplicial)
    (Z : Grothendieck (overSiteDiagram K.simplicial)) :
    Cone (StructuredArrow.proj (op ((totalForget K.simplicial).obj Z))
      (totalForget K.simplicial).op ⋙
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj).obj) where
  pt := ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj).obj.obj
    (op Z)
  π :=
    { app := descentCounitConeLeg K G Z
      naturality := fun _ _ f ↦ descentCounitCone_naturality K G Z f }

/-- The pointwise right-extension lift reconstructs inverse-counit sections. -/
private def descentCounitInvSection (G : Cartesian K.simplicial)
    (Z : (Grothendieck (overSiteDiagram K.simplicial))ᵒᵖ) :
    ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj).obj.obj Z ⟶
      ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj
        ((modulePullback K.simplicial).obj ((modulePushforward K.simplicial).obj G.obj))).obj.obj Z :=
  let f := toAmbient K.simplicial
  let M := (modulePushforward K.simplicial).obj G.obj
  let H := (Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj
  let R := (totalForget K.simplicial).op
  let e := @Cocontinuous.structureMapIso (site K.simplicial) X
    (totalForget K.simplicial) (totalForget_isCocontinuous_site K.simplicial)
    inferInstance inferInstance inferInstance inferInstance (Iso.refl _)
  let N := (f.toTopos.moduleInverseImage X.structureSheaf).obj M
  let c := ((Sheaf.InternalModule.ToInternal.underlying
      (f.toTopos.ringInverseImage.obj X.structureSheaf)).mapIso
        (SheafOfModules.ChangeOfRings.extendRestrictUnitIso e N)).symm ≪≫
    (f.toTopos.moduleInverseImageForgetIso X.structureSheaf).app M ≪≫
    (fullyFaithfulSheafToPresheaf
      (overSiteTotalTopology X.siteTopology K.simplicial) (Type w)).preimageIso
        (X := f.toTopos.inverseImage.obj
          ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M))
        (Y := ((totalForget K.simplicial).sheafPushforwardContinuous (Type w)
          (overSiteTotalTopology X.siteTopology K.simplicial) X.siteTopology).obj
            ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M))
        (isoSheafify (overSiteTotalTopology X.siteTopology K.simplicial)
          ((totalForget K.simplicial).op_comp_isSheaf
            (overSiteTotalTopology X.siteTopology K.simplicial) X.siteTopology
            ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M))).symm
  ((R.isPointwiseRightKanExtensionRanCounit H.obj
      (op ((totalForget K.simplicial).obj Z.unop))).lift (descentCounitCone K G Z.unop)) ≫
    ((ToposHom.ModulePushforward.forgetIso f).inv.app G.obj).hom.app
      (op ((totalForget K.simplicial).obj Z.unop)) ≫ c.inv.hom.app Z

/-- The reconstructed inverse-counit section functions commute with restriction. -/
private theorem descentCounitInvSection_naturality (G : Cartesian K.simplicial)
    {U V : (Grothendieck (overSiteDiagram K.simplicial))ᵒᵖ} (f : U ⟶ V) :
    ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj).obj.map f ≫
        descentCounitInvSection K G V =
      descentCounitInvSection K G U ≫
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj
          ((modulePullback K.simplicial).obj
            ((modulePushforward K.simplicial).obj G.obj))).obj.map f := sorry

/-- The reconstructed inverse-counit functions form a morphism of underlying sheaves. -/
private def descentCounitInvUnderlyingApp (G : Cartesian K.simplicial) :
    (Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj G.obj ⟶
      (Sheaf.InternalModule.ToInternal.underlying (ringSheaf K.simplicial)).obj
        ((modulePullback K.simplicial).obj ((modulePushforward K.simplicial).obj G.obj)) :=
  ObjectProperty.homMk
    { app := descentCounitInvSection K G
      naturality := fun _ _ f ↦ descentCounitInvSection_naturality K G f }

/-- The reconstructed inverse-counit morphism preserves addition and scalar multiplication. -/
private theorem descentCounitInvApp_linear (G : Cartesian K.simplicial) :
    let R := ringSheaf K.simplicial
    let M := G.obj
    let α := descentCounitInvUnderlyingApp K G
    (∀ U (x y : M.val.obj U),
      Sheaf.InternalModule.underlyingApp R α U (x + y) =
        Sheaf.InternalModule.underlyingApp R α U x +
          Sheaf.InternalModule.underlyingApp R α U y) ∧
    (∀ U (r : R.obj.obj U) (x : M.val.obj U),
      Sheaf.InternalModule.underlyingApp R α U (r • x) =
        r • Sheaf.InternalModule.underlyingApp R α U x) := sorry

/-- The inverse-counit reconstruction with its module structure retained. -/
private def descentCounitInvApp (G : Cartesian K.simplicial) :
    G.obj ⟶ (modulePullback K.simplicial).obj ((modulePushforward K.simplicial).obj G.obj) :=
  Sheaf.InternalModule.homOfUnderlying (ringSheaf K.simplicial)
    (descentCounitInvUnderlyingApp K G)
    (descentCounitInvApp_linear K G).1 (descentCounitInvApp_linear K G).2

/-- Reconstructed inverse-counit components are natural in cartesian-module morphisms. -/
private theorem descentCounitInv_naturality {G G' : Cartesian K.simplicial} (f : G ⟶ G') :
    f.hom ≫ descentCounitInvApp K G' =
      descentCounitInvApp K G ≫
        (modulePullback K.simplicial).map ((modulePushforward K.simplicial).map f.hom) := sorry

/-- Cartesian reconstruction gives the inverse of the augmentation counit. -/
@[no_expose] def descentCounitInv :
    (cartesianProperty K.simplicial).ι ⟶
      (cartesianProperty K.simplicial).ι ⋙ modulePushforward K.simplicial ⋙
        modulePullback K.simplicial where
  app := descentCounitInvApp K
  naturality := fun _ _ f ↦ descentCounitInv_naturality K f

/-- Reconstruction and the actual counit on cartesian modules satisfy both inverse laws. -/
theorem descentCounitInv_spec :
    whiskerLeft (cartesianProperty K.simplicial).ι (moduleAdjunction K).counit ≫
        descentCounitInv K = 𝟙 _ ∧
      descentCounitInv K ≫
        whiskerLeft (cartesianProperty K.simplicial).ι (moduleAdjunction K).counit = 𝟙 _ := sorry

/-- A morphism preimage is obtained from the actual unit, direct image, and inverse unit. -/
def modulePullback_preimage {F F' : SheafOfModules.{w} X.structureSheaf}
    (f : (modulePullback K.simplicial).obj F ⟶ (modulePullback K.simplicial).obj F') : F ⟶ F' :=
  (moduleAdjunction K).unit.app F ≫ (modulePushforward K.simplicial).map f ≫
    (descentUnitInv K).app F'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified morphism preimage is inverse to the pullback action on morphisms. -/
theorem modulePullback_preimage_spec :
    (∀ {F F' : SheafOfModules.{w} X.structureSheaf}
      (f : (modulePullback K.simplicial).obj F ⟶ (modulePullback K.simplicial).obj F'),
      (modulePullback K.simplicial).map (modulePullback_preimage K f) = f) ∧
    (∀ {F F' : SheafOfModules.{w} X.structureSheaf} (f : F ⟶ F'),
      modulePullback_preimage K ((modulePullback K.simplicial).map f) = f) := by
  simpa only [modulePullback_preimage] using
    descentPreimage_spec (moduleAdjunction K) (descentUnitInv K) (descentUnitInv_spec K)

/-- Inverse image `a^*` along a hypercovering is full. -/
instance modulePullback_full : (modulePullback K.simplicial).Full := by
  refine ⟨fun f ↦ ⟨modulePullback_preimage K f, (modulePullback_preimage_spec K).1 f⟩⟩

/-- Inverse image `a^*` along a hypercovering is faithful. -/
instance modulePullback_faithful : (modulePullback K.simplicial).Faithful := by
  refine ⟨fun {F F'} f g h ↦ ?_⟩
  have he := congrArg (modulePullback_preimage K) h
  simpa only [(modulePullback_preimage_spec K).2] using he

/-- Inverse image `a^*` along a hypercovering is fully faithful. -/
def modulePullback_fullyFaithful : (modulePullback K.simplicial).FullyFaithful :=
  { preimage := modulePullback_preimage K
    map_preimage := (modulePullback_preimage_spec K).1
    preimage_map := (modulePullback_preimage_spec K).2 }

/-- The unit of `a^* ⊣ a_*` is an isomorphism. -/
theorem unit_app_isIso (F : SheafOfModules.{w} X.structureSheaf) :
    IsIso ((moduleAdjunction K).unit.app F) :=
  ⟨⟨(descentUnitInv K).app F,
    NatTrans.congr_app (descentUnitInv_spec K).1 F,
    NatTrans.congr_app (descentUnitInv_spec K).2 F⟩⟩

/-- The counit of `a^* ⊣ a_*` is an isomorphism precisely on cartesian `O`-modules. -/
theorem counit_app_isIso_iff_isCartesian
    (G : SheafOfModules.{w} (ringSheaf K.simplicial)) :
    IsIso ((moduleAdjunction K).counit.app G) ↔ IsCartesian K.simplicial G :=
  sorry

/-- The counit of `a^* ⊣ a_*` is an isomorphism on a cartesian `O`-module. -/
theorem counit_app_isIso_of_isCartesian
    (G : SheafOfModules.{w} (ringSheaf K.simplicial))
    (h : IsCartesian K.simplicial G) :
    IsIso ((moduleAdjunction K).counit.app G) :=
  ⟨⟨(descentCounitInv K).app ⟨G, h⟩,
    NatTrans.congr_app (descentCounitInv_spec K).1 ⟨G, h⟩,
    NatTrans.congr_app (descentCounitInv_spec K).2 ⟨G, h⟩⟩⟩

/-- An `O`-module on `((C / K)_total, O)` lies in the essential image of `a^*` if and only
if it is cartesian. -/
theorem mem_essImage_iff_isCartesian
    (G : SheafOfModules.{w} (ringSheaf K.simplicial)) :
    (modulePullback K.simplicial).essImage G ↔ IsCartesian K.simplicial G :=
  sorry

/-- The functor `a^*` corestricted to cartesian `O`-modules. -/
def cartesianFunctor :
    SheafOfModules.{w} X.structureSheaf ⥤ Cartesian K.simplicial :=
  (cartesianProperty K.simplicial).lift (modulePullback K.simplicial)
    fun F ↦ modulePullback_isCartesian K.simplicial F

/-- On objects, `cartesianFunctor` is module pullback along `a`. -/
theorem cartesianFunctor_obj (F : SheafOfModules.{w} X.structureSheaf) :
    ((cartesianFunctor K).obj F).obj = (modulePullback K.simplicial).obj F :=
  rfl

/-- The functor sending a cartesian `O`-module to `a_*` of its underlying module. -/
def cartesianInverse :
    Cartesian K.simplicial ⥤ SheafOfModules.{w} X.structureSheaf :=
  (cartesianProperty K.simplicial).ι ⋙ modulePushforward K.simplicial

/-- On objects, `cartesianInverse` is module pushforward along `a`. -/
theorem cartesianInverse_obj (G : Cartesian K.simplicial) :
    (cartesianInverse K).obj G = (modulePushforward K.simplicial).obj G.obj :=
  rfl

/-- The unit isomorphism `𝟭 ≅ a^* ⋙ a_*` of hypercovering descent for modules. -/
def cartesianUnitIso :
    𝟭 (SheafOfModules.{w} X.structureSheaf) ≅
      cartesianFunctor K ⋙ cartesianInverse K :=
  NatIso.ofComponents
    (fun F ↦
      { hom := (moduleAdjunction K).unit.app F
        inv := (descentUnitInv K).app F
        hom_inv_id := NatTrans.congr_app (descentUnitInv_spec K).1 F
        inv_hom_id := NatTrans.congr_app (descentUnitInv_spec K).2 F })
    (by intro F F' f; exact (moduleAdjunction K).unit.naturality f)

/-- The component of `cartesianUnitIso` at `F` is the adjunction unit. -/
theorem cartesianUnitIso_hom_app (F : SheafOfModules.{w} X.structureSheaf) :
    (cartesianUnitIso K).hom.app F = (moduleAdjunction K).unit.app F :=
  rfl

/-- The counit isomorphism `a_* ⋙ a^* ≅ 𝟭` on cartesian `O`-modules. -/
def cartesianCounitIso :
    cartesianInverse K ⋙ cartesianFunctor K ≅ 𝟭 (Cartesian K.simplicial) :=
  NatIso.ofComponents
    (fun G ↦
      (cartesianProperty K.simplicial).isoMk
        { hom := (moduleAdjunction K).counit.app G.obj
          inv := (descentCounitInv K).app G
          hom_inv_id := NatTrans.congr_app (descentCounitInv_spec K).1 G
          inv_hom_id := NatTrans.congr_app (descentCounitInv_spec K).2 G })
    (by
      intro G G' f
      apply (cartesianProperty K.simplicial).ι.map_injective
      exact (moduleAdjunction K).counit.naturality f.hom)

/-- The component of `cartesianCounitIso` at `G` is the adjunction counit on the underlying
module. -/
theorem cartesianCounitIso_hom_app_hom (G : Cartesian K.simplicial) :
    ((cartesianCounitIso K).hom.app G).hom =
      (moduleAdjunction K).counit.app G.obj :=
  rfl

/-- If `K` is a hypercovering of the terminal presheaf, then `a^*` implements an equivalence
between `O_C`-modules and cartesian `O`-modules, with quasi-inverse `a_*`. -/
def cartesianEquivalence :
    SheafOfModules.{w} X.structureSheaf ≌ Cartesian K.simplicial :=
  CategoryTheory.Equivalence.mk (cartesianFunctor K) (cartesianInverse K)
    (cartesianUnitIso K) (cartesianCounitIso K)

/-- The forward functor of `cartesianEquivalence` is `a^*` corestricted to cartesian
`O`-modules. -/
theorem cartesianEquivalence_functor :
    (cartesianEquivalence K).functor = cartesianFunctor K :=
  rfl

/-- The inverse functor of `cartesianEquivalence` is `a_*` on cartesian `O`-modules. -/
theorem cartesianEquivalence_inverse :
    (cartesianEquivalence K).inverse = cartesianInverse K :=
  rfl

end RingedSite.Localization.AtSimplicialSR
