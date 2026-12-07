module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear

@[expose] public section
open CategoryTheory Opposite
noncomputable section
universe u v w v' w'
namespace SheafOfModules.CoefficientEquivalence
variable {C : Type v} [Category.{w} C] {D : Type v'} [Category.{w'} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (e : C ≌ D)
variable [e.functor.IsContinuous J K] [e.inverse.IsContinuous K J]
variable {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
variable (φ : S ≅ (e.functor.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- The reverse coefficient morphism is restriction along the actual counit
followed by the supplied coefficient inverse. -/
def reverse : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{u} K J).obj S :=
  ObjectProperty.homMk
    (Functor.whiskerRight (NatTrans.op e.counit) R.obj ≫
      e.inverse.op.whiskerLeft φ.inv.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The first coefficient triangle is the supplied ring isomorphism's inverse law. -/
theorem first : Functor.whiskerRight (NatTrans.op e.counit) R.obj =
    (reverse e φ).hom ≫ e.inverse.op.whiskerLeft φ.hom.hom := by
  let iso : S.obj ≅ e.functor.op ⋙ R.obj := (sheafToPresheaf J RingCat.{u}).mapIso φ
  apply NatTrans.ext
  funext U
  change R.obj.map (e.counit.app U.unop).op =
    (R.obj.map (e.counit.app U.unop).op ≫ iso.inv.app (e.inverse.op.obj U)) ≫
      iso.hom.app (e.inverse.op.obj U)
  rw [Category.assoc, iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The second coefficient triangle combines naturality and the actual
unit/counit triangle of e. It asserts an equation of the displayed maps. -/
theorem second : φ.hom.hom ≫ e.functor.op.whiskerLeft (reverse e φ).hom ≫
    Functor.whiskerRight (NatTrans.op e.unit) S.obj = 𝟙 S.obj := by
  let iso : S.obj ≅ e.functor.op ⋙ R.obj := (sheafToPresheaf J RingCat.{u}).mapIso φ
  apply NatTrans.ext
  funext U
  change iso.hom.app U ≫ (R.obj.map (e.counit.app (e.functor.obj U.unop)).op ≫
    iso.inv.app (e.functor.op ⋙ e.inverse.op |>.obj U)) ≫
    S.obj.map (e.unit.app U.unop).op = 𝟙 _
  simp only [Category.assoc]
  erw [← iso.inv.naturality (e.unit.app U.unop).op]
  change iso.hom.app U ≫ R.obj.map (e.counit.app (e.functor.obj U.unop)).op ≫
    R.obj.map (e.functor.map (e.unit.app U.unop)).op ≫ iso.inv.app U = 𝟙 _
  rw [← Category.assoc (R.obj.map _), ← R.obj.map_comp, ← op_comp]
  erw [e.functor_unit_comp]
  change iso.hom.app U ≫ R.obj.map (𝟙 (e.functor.op.obj U)) ≫ iso.inv.app U = 𝟙 _
  rw [R.obj.map_id]
  erw [Category.id_comp]
  exact iso.hom_inv_id_app U

/-- Both module functors are explicit pushforwards along the two site functors. -/
def equivalence : SheafOfModules.{u} R ≌ SheafOfModules.{u} S :=
  SheafOfModules.pushforwardPushforwardEquivalence e φ.hom (reverse e φ)
    (first e φ) (second e φ)

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the regular module along the coefficient isomorphism.
Both maps are the supplied coefficient maps on sections. -/
def unitIso :
    (equivalence e φ).functor.obj (SheafOfModules.unit R) ≅
      SheafOfModules.unit S :=
  let iso : S.obj ≅ e.functor.op ⋙ R.obj :=
    (sheafToPresheaf J RingCat.{u}).mapIso φ
  (SheafOfModules.fullyFaithfulForget S).preimageIso <|
    PresheafOfModules.isoMk (fun U ↦
      let M := ((equivalence e φ).functor.obj (SheafOfModules.unit R)).val.obj U
      let N := (SheafOfModules.unit S).val.obj U
      { hom := @ModuleCat.ofHom (S.obj.obj U) _ M N
          M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
          { toFun := iso.inv.app U
            map_add' := (iso.inv.app U).hom.map_add
            map_smul' := by
              intro r x
              change iso.inv.app U ((show R.obj.obj (e.functor.op.obj U) from iso.hom.app U r) *
                (show R.obj.obj (e.functor.op.obj U) from x)) =
                r * iso.inv.app U x
              rw [map_mul]
              have h := congrArg (fun f ↦ f r) (iso.hom_inv_id_app U)
              change iso.inv.app U (iso.hom.app U r) = r at h
              rw [h] }
        inv := @ModuleCat.ofHom (S.obj.obj U) _ N M
          N.isAddCommGroup N.isModule M.isAddCommGroup M.isModule
          { toFun := iso.hom.app U
            map_add' := (iso.hom.app U).hom.map_add
            map_smul' := by intro r x; exact (iso.hom.app U).hom.map_mul r x }
        hom_inv_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact congrArg (fun f ↦ f x) (iso.inv_hom_id_app U)
        inv_hom_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact congrArg (fun f ↦ f x) (iso.hom_inv_id_app U) })
      (by
        intro U V f
        ext x
        exact congrArg (fun g ↦ g x) (iso.inv.naturality f))

/-- The inverse functor transports the regular module back using the same
coefficient comparison and the specified module-equivalence unit. -/
def inverseUnitIso :
    (equivalence e φ).inverse.obj (SheafOfModules.unit S) ≅
      SheafOfModules.unit R :=
  (equivalence e φ).inverse.mapIso (unitIso e φ).symm ≪≫
    (equivalence e φ).unitIso.symm.app (SheafOfModules.unit R)

/-- The inverse pushforward is a specified left adjoint to the original pushforward. -/
def adjunction : SheafOfModules.pushforward.{u} (reverse e φ) ⊣
    SheafOfModules.pushforward.{u} φ.hom :=
  (equivalence e φ).symm.toAdjunction

section Tensor

open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite

local infixr:70 (priority := high) " ⊗ " => CategoryTheory.MonoidalCategory.tensorObj

variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O : Sheaf J CommRingCat.{u}} {O' : Sheaf K CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a bilinear pairing along the specified site functor and coefficient map.
Its value on sections is the original pairing, with scalars restricted by `b`. -/
def pushBilinear (F : C ⥤ D) [F.IsContinuous J K]
    (b : ringSheaf J O ⟶
      (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringSheaf K O'))
    {M N H : ringedSiteModuleCategory.{v', w', u, u} K O'}
    (t : BilinearMap O' M N H) :
    BilinearMap O ((SheafOfModules.pushforward b).obj M)
      ((SheafOfModules.pushforward b).obj N) ((SheafOfModules.pushforward b).obj H) where
  app U :=
    { toFun := fun x ↦
        { toFun := fun y ↦ t.app (F.op.obj U) x y
          map_add' := (t.app (F.op.obj U) x).map_add
          map_smul' := by
            intro r y
            exact (t.app (F.op.obj U) x).map_smul (b.hom.app U r) y }
      map_add' := by
        intro x x'
        ext y
        exact congrArg (fun f ↦ f y) ((t.app (F.op.obj U)).map_add x x')
      map_smul' := by
        intro r x
        ext y
        exact congrArg (fun f ↦ f y)
          ((t.app (F.op.obj U)).map_smul (b.hom.app U r) x) }
  naturality f x y := t.naturality (F.map f.unop).op x y

variable (ψ : ringSheaf J O ≅
  (e.functor.sheafPushforwardContinuous RingCat.{u} J K).obj (ringSheaf K O'))

set_option backward.isDefEq.respectTransparency false in
/-- Bilinear adjunction for the already specified module equivalence.
The two maps use its actual unit and counit, so no tensor inverse is selected. -/
def bilinearHomEquiv
    (M N : ringedSiteModuleCategory.{v', w', u, u} K O')
    (H : ringedSiteModuleCategory.{v, w, u, u} J O) :
    BilinearMap O' M N ((equivalence e ψ).inverse.obj H) ≃
      BilinearMap O ((equivalence e ψ).functor.obj M)
        ((equivalence e ψ).functor.obj N) H where
  toFun t := (pushBilinear e.functor ψ.hom t).map
    (𝟙 ((equivalence e ψ).functor.obj M).val)
    (𝟙 ((equivalence e ψ).functor.obj N).val)
    ((equivalence e ψ).counitIso.hom.app H).val
  invFun t := (pushBilinear e.inverse (reverse e ψ) t).map
    ((equivalence e ψ).unitIso.hom.app M).val
    ((equivalence e ψ).unitIso.hom.app N).val
    (𝟙 ((equivalence e ψ).inverse.obj H).val)
  left_inv t := by
    apply PresheafOfModules.BilinearMap.ext
    intro U x y
    simp only [PresheafOfModules.BilinearMap.map_app]
    change ((equivalence e ψ).inverse.map
      ((equivalence e ψ).counitIso.hom.app H)).val.app U
        (t.app (e.functor.op.obj (e.inverse.op.obj U))
          (M.val.map (e.counit.app U.unop).op x)
          (N.val.map (e.counit.app U.unop).op y)) = t.app U x y
    rw (config := { transparency := .all }) [← t.naturality (e.counit.app U.unop).op]
    exact congrArg (fun f ↦ f.val.app U (t.app U x y))
      ((equivalence e ψ).unit_inverse_comp H)
  right_inv t := by
    apply PresheafOfModules.BilinearMap.ext
    intro U x y
    simp only [PresheafOfModules.BilinearMap.map_app]
    change H.val.map (e.unit.app U.unop).op
      (t.app (e.inverse.op.obj (e.functor.op.obj U))
        (((equivalence e ψ).functor.map
          ((equivalence e ψ).unitIso.hom.app M)).val.app U x)
        (((equivalence e ψ).functor.map
          ((equivalence e ψ).unitIso.hom.app N)).val.app U y)) = t.app U x y
    rw (config := { transparency := .all }) [t.naturality (e.unit.app U.unop).op]
    have hx := congrArg (fun f ↦ f.val.app U x) ((equivalence e ψ).functor_unit_comp M)
    have hy := congrArg (fun f ↦ f.val.app U y) ((equivalence e ψ).functor_unit_comp N)
    change _ = x at hx
    change _ = y at hy
    rw (config := { transparency := .all }) [hx, hy]
    rfl

/-- The tensor-Hom universal property transported through the specified equivalence. -/
def tensorHomEquiv
    (M N : ringedSiteModuleCategory.{v', w', u, u} K O')
    (H : ringedSiteModuleCategory.{v, w, u, u} J O) :
    ((equivalence e ψ).functor.obj (M ⊗ N) ⟶ H) ≃
      ((equivalence e ψ).functor.obj M ⊗ (equivalence e ψ).functor.obj N ⟶ H) :=
  ((equivalence e ψ).toAdjunction.homEquiv (M ⊗ N) H).trans
    (BilinearMap.homEquiv.symm.trans
      ((bilinearHomEquiv e ψ M N H).trans BilinearMap.homEquiv))

/-- The comparison from the tensor of the transported modules to the transport of
 their tensor, given by the ordinary pure tensor pairing on sections. -/
def tensorComparison
    (M N : ringedSiteModuleCategory.{v', w', u, u} K O') :
    (equivalence e ψ).functor.obj M ⊗ (equivalence e ψ).functor.obj N ⟶
      (equivalence e ψ).functor.obj (M ⊗ N) :=
  (pushBilinear e.functor ψ.hom (BilinearMap.ofHom (𝟙 (M ⊗ N)))).hom

/-- The tensor comparison sends a pure tensor of sections to the same pure tensor
 on the specified source-site object. -/
@[simp]
theorem tensorComparison_tensorSection
    (M N : ringedSiteModuleCategory.{v', w', u, u} K O') (U : Cᵒᵖ)
    (x : ((equivalence e ψ).functor.obj M).val.obj U)
    (y : ((equivalence e ψ).functor.obj N).val.obj U) :
    (tensorComparison e ψ M N).val.app U (tensorSection O U x y) =
      tensorSection O' (e.functor.op.obj U) x y :=
  (BilinearMap.hom_tensorSection _ U x y).trans
    (BilinearMap.ofHom_app (𝟙 (M ⊗ N)) (e.functor.op.obj U) x y)

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with the actual comparison is the transported tensor-Hom equivalence. -/
theorem tensorHomEquiv_apply
    (M N : ringedSiteModuleCategory.{v', w', u, u} K O')
    (H : ringedSiteModuleCategory.{v, w, u, u} J O)
    (f : (equivalence e ψ).functor.obj (M ⊗ N) ⟶ H) :
    tensorHomEquiv e ψ M N H f = tensorComparison e ψ M N ≫ f := by
  apply BilinearMap.tensorHom_ext
  intro U x y
  let a := ((equivalence e ψ).toAdjunction.homEquiv (M ⊗ N) H) f
  change ((bilinearHomEquiv e ψ M N H (BilinearMap.ofHom a)).hom.val.app U).hom
      (tensorSection O U x y) = _
  rw [BilinearMap.hom_tensorSection]
  change ((pushBilinear e.functor ψ.hom (BilinearMap.ofHom a)).map
    (𝟙 ((equivalence e ψ).functor.obj M).val)
    (𝟙 ((equivalence e ψ).functor.obj N).val)
    ((equivalence e ψ).counitIso.hom.app H).val).app U x y = _
  rw (config := { transparency := .all }) [PresheafOfModules.BilinearMap.map_app]
  change ((equivalence e ψ).counitIso.hom.app H).val.app U
    ((BilinearMap.ofHom a).app (e.functor.op.obj U) x y) = _
  rw [BilinearMap.ofHom_app]
  change (((equivalence e ψ).functor.map a ≫
        (equivalence e ψ).counitIso.hom.app H).val.app U)
      (tensorSection O' (e.functor.op.obj U) x y) =
    (f.val.app U) ((tensorComparison e ψ M N).val.app U
      (tensorSection O U x y))
  have hf := ((equivalence e ψ).toAdjunction.homEquiv (M ⊗ N) H).symm_apply_apply f
  change (equivalence e ψ).functor.map
      (((equivalence e ψ).toAdjunction.homEquiv (M ⊗ N) H) f) ≫
        (equivalence e ψ).counitIso.hom.app H = f at hf
  rw [hf]
  rw [tensorComparison_tensorSection]
  rfl

/-- The specified tensor comparison is invertible by its tensor-Hom universal property. -/
theorem tensorComparison_isIso
    (M N : ringedSiteModuleCategory.{v', w', u, u} K O') :
    IsIso (tensorComparison e ψ M N) := by
  apply isIso_of_coyoneda_map_bijective
  intro H
  change Function.Bijective (fun f : (equivalence e ψ).functor.obj (M ⊗ N) ⟶ H ↦
    tensorComparison e ψ M N ≫ f)
  simpa only [← tensorHomEquiv_apply] using (tensorHomEquiv e ψ M N H).bijective

/-- Transport of the actual monoidal tensor, with its inverse justified by the
 proved universal property of the specified comparison. -/
def tensorIso
    (M N : ringedSiteModuleCategory.{v', w', u, u} K O') :
    (equivalence e ψ).functor.obj (M ⊗ N) ≅
      (equivalence e ψ).functor.obj M ⊗ (equivalence e ψ).functor.obj N :=
  letI := tensorComparison_isIso e ψ M N
  (asIso (tensorComparison e ψ M N)).symm

/-- Transport of the actual monoidal tensor unit, normalized through the regular module. -/
def tensorUnitIso :
    (equivalence e ψ).functor.obj (𝟙_ (ringedSiteModuleCategory.{v', w', u, u} K O')) ≅
      (𝟙_ (ringedSiteModuleCategory.{v, w, u, u} J O)) :=
  (equivalence e ψ).functor.mapIso (SheafOfModules.RingedSite.unitIsoTensorUnit (J := K) (𝒪 := O')).symm ≪≫
    unitIso e ψ ≪≫ SheafOfModules.RingedSite.unitIsoTensorUnit (J := J) (𝒪 := O)

/-- Tensor transport for the same inverse functor, obtained by the specified
 module-equivalence unit and counit. -/
def inverseTensorIso
    (M N : ringedSiteModuleCategory.{v, w, u, u} J O) :
    (equivalence e ψ).inverse.obj (M ⊗ N) ≅
      (equivalence e ψ).inverse.obj M ⊗ (equivalence e ψ).inverse.obj N :=
  (equivalence e ψ).inverse.mapIso
      ((equivalence e ψ).counitIso.symm.app M ⊗ᵢ
        (equivalence e ψ).counitIso.symm.app N) ≪≫
    (equivalence e ψ).inverse.mapIso
      (tensorIso e ψ ((equivalence e ψ).inverse.obj M)
        ((equivalence e ψ).inverse.obj N)).symm ≪≫
    (equivalence e ψ).unitIso.symm.app _

/-- Actual tensor-unit transport for the same inverse functor. -/
def inverseTensorUnitIso :
    (equivalence e ψ).inverse.obj (𝟙_ (ringedSiteModuleCategory.{v, w, u, u} J O)) ≅
      (𝟙_ (ringedSiteModuleCategory.{v', w', u, u} K O')) :=
  (equivalence e ψ).inverse.mapIso (tensorUnitIso e ψ).symm ≪≫
    (equivalence e ψ).unitIso.symm.app _

end Tensor

end SheafOfModules.CoefficientEquivalence
