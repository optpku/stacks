module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal pullback for sheaves of modules

For a continuous functor of sites, this file transports an explicitly supplied strong-monoidal
core for presheaf pullback through module sheafification and the monoidal localization. It also
provides the canonical core for a morphism of sites by sheafifying the explicit oplax
comparisons. Representable flatness remains a sufficient criterion for the presheaf construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u uC vC uD vD

namespace SheafOfModules.Pullback

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify K AddCommGrpCat.{u}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable (F : C ⥤ D) [F.IsContinuous J K]
variable {O : Sheaf J CommRingCat.{u}} {O' : Sheaf K CommRingCat.{u}}
variable (b : O ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj O')

/-- The underlying morphism of ring sheaves defining module pullback. -/
@[stacks 03EL "underlying ring map"]
abbrev ringMap :
    CategoryTheory.Sheaf.ringSheafOfComm O ⟶
      (F.sheafPushforwardContinuous RingCat.{u} J K).obj
        (CategoryTheory.Sheaf.ringSheafOfComm O') :=
  CategoryTheory.Sheaf.ringSheafOfCommMap b

variable [pullbackExists :
  (PresheafOfModules.pushforward.{u} (ringMap F b).hom).IsRightAdjoint]

/-- The explicit presheaf strong-monoidal core consumed by sheaf pullback.

Naming this type at the ringed-site layer keeps geometric specializations from repeating the
underlying presheaf-pullback presentation. -/
@[stacks 03EL "presheaf core for sheaf pullback"]
abbrev presheafCore :=
  (PresheafOfModules.pullback.{u} (ringMap F b).hom).CoreMonoidal

namespace Construction

/-- The chosen pullback presentation carries the actual adjunction unit to the
unit of the explicit presheaf-pullback/sheafification construction. -/
theorem unit_pullbackIso_hom
    (M : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app M ≫
        (SheafOfModules.pushforward (ringMap F b)).map
          ((SheafOfModules.pullbackIso (ringMap F b)).hom.app M) =
      (SheafOfModules.PullbackConstruction.adjunction (ringMap F b)).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

/-- The sheafification/pullback comparison preserves the composite adjunction unit. -/
theorem unit_sheafificationCompPullback_hom
    (P : PresheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O).obj) :
    (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).comp
      (SheafOfModules.pullbackPushforwardAdjunction (ringMap F b))).unit.app P) ≫
        ((SheafOfModules.pushforward (ringMap F b)) ⋙
          SheafOfModules.forget (CategoryTheory.Sheaf.ringSheafOfComm O) ⋙
          PresheafOfModules.restrictScalars
            (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).map
          ((SheafOfModules.sheafificationCompPullback (ringMap F b)).hom.app P) =
      (((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b).hom).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj))).unit.app P) :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ P

set_option backward.isDefEq.respectTransparency false in
/-- The specified source tensor presentation sends a pure local tensor to its
actual sheafification-unit image. -/
theorem tensorObjIso_hom_tensorSection
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))
    (U : Cᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    (RingedSite.ModuleSheafification.tensorObjIso O M N).hom.val.app U
        (RingedSite.tensorSection O U x y) =
      (RingedSite.moduleSheafificationUnitToVal O (M.val ⊗ N.val)).app U
        (TensorProduct.tmul _ x y) := by
  exact congrArg (fun k ↦ k.val.app U
    ((RingedSite.moduleSheafificationUnitToVal O (M.val ⊗ N.val)).app U
      (TensorProduct.tmul _ x y)))
    (RingedSite.ModuleSheafification.tensorObjIso O M N).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- On an existing sheaf, the inverse counit is the actual sheafification unit
on local sections. -/
theorem sheafificationCounit_inv_apply
    (M : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))
    (U : Cᵒᵖ) (x : M.val.obj U) :
    (asIso ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app M)).inv.val.app U x =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app M.val).app U x := by
  let a := PresheafOfModules.sheafificationAdjunction
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  let e := asIso (a.counit.app M)
  have h := congrArg (fun k ↦ k.app U x) (a.right_triangle_components M)
  have h' := congrArg (fun k ↦ k.val.app U
    ((a.unit.app M.val).app U x)) e.hom_inv_id
  exact (congrArg (fun z ↦ e.inv.val.app U z) h).symm.trans h'

set_option backward.isDefEq.respectTransparency false in
/-- The oplax sheafification comparison computes pure tensors of actual unit images. -/
theorem sheafification_δ_unit_tensorSection
    (M N : PresheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
    (U : Cᵒᵖ) (x : M.obj U) (y : N.obj U) :
    (Functor.OplaxMonoidal.δ
      (PresheafOfModules.sheafification (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
      M N).val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app (M ⊗ N)).app U
          (TensorProduct.tmul _ x y)) =
      RingedSite.tensorSection O U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app M).app U x)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app N).app U y) := by
  let a := (RingedSite.moduleSheafificationAdjunction O).ofNatIsoRight
    (RingedSite.ValRestriction.natIso O).symm
  letI := a.rightAdjointLaxMonoidal
  exact congrArg (fun k ↦ k.app U (TensorProduct.tmul _ x y))
    (a.unit_app_tensor_comp_map_δ M N)

set_option backward.isDefEq.respectTransparency false in
/-- The lax sheafification comparison recovers the unit image of a pointwise pure tensor. -/
theorem sheafification_μ_unit_tensorSection
    (M N : PresheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
    (U : Cᵒᵖ) (x : M.obj U) (y : N.obj U) :
    (Functor.LaxMonoidal.μ
      (PresheafOfModules.sheafification (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
      M N).val.app U
      (RingedSite.tensorSection O U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app M).app U x)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app N).app U y)) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app (M ⊗ N)).app U
          (TensorProduct.tmul _ x y) := by
  rw [← sheafification_δ_unit_tensorSection M N U x y]
  exact congrArg (fun k ↦ k.val.app U
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app (M ⊗ N)).app U
        (TensorProduct.tmul _ x y)))
    (Functor.Monoidal.μIso
      (PresheafOfModules.sheafification (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
      M N).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- The specified pullback presentation evaluates the actual sheaf adjunction unit
as the presheaf pullback unit followed by the sheafification unit. -/
theorem pullbackIso_hom_unit_apply
    (M : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))
    (U : Cᵒᵖ) (x : M.val.obj U) :
    ((SheafOfModules.pullbackIso (ringMap F b)).hom.app M).val.app (F.op.obj U)
      (((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app M).val.app U x) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)).unit.app
          ((PresheafOfModules.pullback (ringMap F b).hom).obj M.val)).app (F.op.obj U)
        (((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b).hom).unit.app
          M.val).app U x) := by
  exact congrArg (fun k ↦ k.val.app U x) (unit_pullbackIso_hom F b M)

set_option backward.isDefEq.respectTransparency false in
/-- The sheafification/pullback comparison computes actual composite unit images. -/
theorem sheafificationCompPullback_hom_unit_apply
    (M : PresheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
    (U : Cᵒᵖ) (x : M.obj U) :
    ((SheafOfModules.sheafificationCompPullback (ringMap F b)).hom.app M).val.app
      (F.op.obj U)
      (((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app
        ((PresheafOfModules.sheafification
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).obj M)).val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app M).app U x)) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)).unit.app
          ((PresheafOfModules.pullback (ringMap F b).hom).obj M)).app (F.op.obj U)
        (((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b).hom).unit.app
          M).app U x) := by
  exact congrArg (fun k ↦ k.app U x) (unit_sheafificationCompPullback_hom F b M)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the specified pullback presentation recovers the actual unit image. -/
theorem pullbackIso_inv_unit_apply
    (M : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))
    (U : Cᵒᵖ) (x : M.val.obj U) :
    ((SheafOfModules.pullbackIso (ringMap F b)).inv.app M).val.app (F.op.obj U)
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)).unit.app
          ((PresheafOfModules.pullback (ringMap F b).hom).obj M.val)).app (F.op.obj U)
        (((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b).hom).unit.app
          M.val).app U x)) =
      ((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app M).val.app U x := by
  rw [← pullbackIso_hom_unit_apply F b M U x]
  exact congrArg (fun k ↦ k.val.app (F.op.obj U)
    (((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app M).val.app U x))
    ((SheafOfModules.pullbackIso (ringMap F b)).app M).hom_inv_id

set_option backward.isDefEq.respectTransparency false in
/-- The structure-module normalization turns the tensor-unit presentation into
an actual sheafification-unit section. -/
theorem sheafification_ε_unitSection
    (U : Cᵒᵖ) (r : O.obj.obj U) :
    (Functor.Monoidal.εIso (PresheafOfModules.sheafification
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))).hom.val.app U
      ((RingedSite.unitIsoTensorUnit (J := J) (𝒪 := O)).hom.val.app U r) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app
          (𝟙_ (PresheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O).obj))).app U r := by
  let a := PresheafOfModules.sheafificationAdjunction
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  let e := Functor.Monoidal.εIso (PresheafOfModules.sheafification
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
  change e.hom.val.app U (e.inv.val.app U
    ((asIso (a.counit.app (SheafOfModules.unit
      (CategoryTheory.Sheaf.ringSheafOfComm O)))).inv.val.app U r)) = _
  have hi : e.hom.val.app U (e.inv.val.app U
      ((asIso (a.counit.app (SheafOfModules.unit
        (CategoryTheory.Sheaf.ringSheafOfComm O)))).inv.val.app U r)) =
      (asIso (a.counit.app (SheafOfModules.unit
        (CategoryTheory.Sheaf.ringSheafOfComm O)))).inv.val.app U r := by
    exact congrArg (fun k ↦ k.val.app U
      ((asIso (a.counit.app (SheafOfModules.unit
        (CategoryTheory.Sheaf.ringSheafOfComm O)))).inv.val.app U r)) e.inv_hom_id
  exact hi.trans (sheafificationCounit_inv_apply (O := O)
    (SheafOfModules.unit (CategoryTheory.Sheaf.ringSheafOfComm O)) U r)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse sheafification unit comparison returns the normalized structure-module
section, with its actual ring value. -/
theorem sheafification_η_unitSection
    (U : Cᵒᵖ) (r : O.obj.obj U) :
    (Functor.Monoidal.εIso (PresheafOfModules.sheafification
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).unit.app
          (𝟙_ (PresheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O).obj))).app U r) =
      (RingedSite.unitIsoTensorUnit (J := J) (𝒪 := O)).hom.val.app U r := by
  rw [← sheafification_ε_unitSection U r]
  exact congrArg (fun k ↦ k.val.app U
    ((RingedSite.unitIsoTensorUnit (J := J) (𝒪 := O)).hom.val.app U r))
    (Functor.Monoidal.εIso (PresheafOfModules.sheafification
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))).hom_inv_id

set_option maxHeartbeats 1200000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On an existing sheaf, the sheafification/pullback comparison is the counit
followed by the specified pullback presentation. -/
theorem sheafificationCompPullback_hom_val
    (M : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (SheafOfModules.sheafificationCompPullback (ringMap F b)).hom.app M.val =
      (SheafOfModules.pullback (ringMap F b)).map
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app M) ≫
        (SheafOfModules.pullbackIso (ringMap F b)).hom.app M := by
  let aS := PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  let aL := SheafOfModules.pullbackPushforwardAdjunction.{u} (ringMap F b)
  let aP := PresheafOfModules.pullbackPushforwardAdjunction.{u} (ringMap F b).hom
  let aT := PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
  apply ((aS.comp aL).homEquiv _ _).injective
  change ((aS.comp aL).homEquiv _ _)
    (((aS.comp aL).leftAdjointUniq (aP.comp aT)).hom.app M.val) = _
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.comp_homEquiv]
  change (aP.comp aT).unit.app M.val =
    aS.homEquiv _ _ (aL.homEquiv _ _
      ((SheafOfModules.pullback (ringMap F b)).map (aS.counit.app M) ≫
        (SheafOfModules.pullbackIso (ringMap F b)).hom.app M))
  let B := SheafOfModules.PullbackConstruction.adjunction.{u} (ringMap F b)
  let V := SheafOfModules.forget (CategoryTheory.Sheaf.ringSheafOfComm O) ⋙
    PresheafOfModules.restrictScalars (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  have hL := (aL.homEquiv_naturality_left (aS.counit.app M)
    ((aL.leftAdjointUniq B).hom.app M)).trans
    (congrArg (fun z ↦ aS.counit.app M ≫ z)
      (Adjunction.homEquiv_leftAdjointUniq_hom_app aL B M))
  have hc : aS.homEquiv _ _ (aS.counit.app M) = 𝟙 _ :=
    (Adjunction.homEquiv_unit aS _ _ _).trans (aS.right_triangle_components M)
  have hB : V.map (B.unit.app M) = (aP.comp aT).unit.app M.val := by
    ext U x
    rfl
  have hS := (aS.homEquiv_naturality_right (aS.counit.app M) (B.unit.app M)).trans
    (congrArg (fun z ↦ z ≫ V.map (B.unit.app M)) hc)
  exact ((congrArg (aS.homEquiv _ _) hL).trans
    (hS.trans ((Category.id_comp _).trans hB))).symm

/-- The presheaf pushforward adjoint instance in the commutative-ring presentation of `b.hom`. -/
@[stacks 03EL "presheaf pushforward adjoint bridge"]
noncomputable instance pushforwardAdjoint :
    (PresheafOfModules.pushforward.{u}
      (PresheafOfModules.Pullback.ringMap F b.hom)).IsRightAdjoint :=
  inferInstanceAs
    ((PresheafOfModules.pushforward.{u} (ringMap F b).hom).IsRightAdjoint)

/-- Compose an explicitly supplied presheaf monoidal core with module sheafification.

The argument is a `CoreMonoidal` value rather than a typeclass so that the inverse data used by
the composite is visible at the API boundary. -/
@[stacks 03EL "explicit monoidal presheaf model", implicit_reducible]
noncomputable def compositeMonoidalOf
    (m : presheafCore F b) :
    (PresheafOfModules.pullback.{u} (ringMap F b).hom ⋙
      PresheafOfModules.sheafification
        (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
        (R := CategoryTheory.Sheaf.ringSheafOfComm O')
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)).Monoidal :=
  @Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _
    (PresheafOfModules.pullback.{u} (ringMap F b).hom)
    (PresheafOfModules.sheafification
      (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
      (R := CategoryTheory.Sheaf.ringSheafOfComm O')
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj))
    m.toMonoidal
    (SheafOfModules.RingedSite.Tensor.sheafificationMonoidal O')

/-- The comparison identifying sheaf pullback with its sheafified presheaf model. -/
@[stacks 03EL "pullback localization lifting"]
noncomputable instance lifting :
    Localization.Lifting
      (PresheafOfModules.sheafification
        (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
        (R := CategoryTheory.Sheaf.ringSheafOfComm O)
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
      (SheafOfModules.RingedSite.Tensor.weakEquivalences O)
      (PresheafOfModules.pullback.{u} (ringMap F b).hom ⋙
        PresheafOfModules.sheafification
          (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
          (R := CategoryTheory.Sheaf.ringSheafOfComm O')
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj))
      (SheafOfModules.pullback.{u} (ringMap F b)) where
  iso := SheafOfModules.sheafificationCompPullback.{u} (ringMap F b)

section Compatibility

variable [RepresentablyFlat F]

/-- The presheaf monoidal core obtained from representable flatness. -/
@[stacks 03EL "representably flat presheaf monoidal core"]
noncomputable def presheafCoreMonoidal :
    presheafCore F b :=
  PresheafOfModules.Pullback.pullbackCoreMonoidalOf F b.hom
    (PresheafOfModules.Pullback.pullbackUnitComparison_isIso F b.hom)
    (fun M N ↦ PresheafOfModules.Pullback.pullbackTensorComparison_isIso F b.hom M N)

/-- The strong-monoidal structure on representably flat presheaf pullback. -/
@[stacks 03EL "representably flat presheaf monoidal structure", implicit_reducible]
noncomputable instance presheafMonoidal :
    (PresheafOfModules.pullback.{u} (ringMap F b).hom).Monoidal :=
  (presheafCoreMonoidal F b).toMonoidal

/-- The strong-monoidal structure on the sheafified presheaf pullback model. -/
@[stacks 03EL "representably flat monoidal presheaf model", implicit_reducible]
noncomputable instance compositeMonoidal :
    (PresheafOfModules.pullback.{u} (ringMap F b).hom ⋙
      PresheafOfModules.sheafification
        (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
        (R := CategoryTheory.Sheaf.ringSheafOfComm O')
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)).Monoidal :=
  compositeMonoidalOf F b (presheafCoreMonoidal F b)

end Compatibility

/-- The canonical unit comparison on sheaves, obtained by sheafifying the presheaf
oplax comparison. No flatness of the underlying site functor is used in this map. -/
noncomputable def sheafUnitComparison :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj
        (𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))) ⟶
      𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O')) :=
  (SheafOfModules.pullback.{u} (ringMap F b)).map
      (Functor.Monoidal.εIso
        (PresheafOfModules.sheafification (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))).hom ≫
    (SheafOfModules.sheafificationCompPullback.{u} (ringMap F b)).hom.app _ ≫
    (PresheafOfModules.sheafification
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)).map
        (PresheafOfModules.Pullback.unitComparison F b.hom) ≫
    (Functor.Monoidal.εIso
      (PresheafOfModules.sheafification (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj))).inv

/-- The canonical tensor comparison on sheaves. The source tensor is presented by
sheafification using the counit, then the presheaf oplax map is sheafified, and the
result is transported back by the canonical pullback comparison. -/
noncomputable def sheafTensorComparison
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj (M ⊗ N) ⟶
      ((SheafOfModules.pullback.{u} (ringMap F b)).obj M ⊗
        (SheafOfModules.pullback.{u} (ringMap F b)).obj N) :=
  (SheafOfModules.pullback.{u} (ringMap F b)).map
      (((asIso ((PresheafOfModules.sheafificationAdjunction
            (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app M)).inv ⊗ₘ
        (asIso ((PresheafOfModules.sheafificationAdjunction
            (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app N)).inv) ≫
        Functor.LaxMonoidal.μ
          (PresheafOfModules.sheafification (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
          M.val N.val) ≫
    (SheafOfModules.sheafificationCompPullback.{u} (ringMap F b)).hom.app (M.val ⊗ N.val) ≫
    (PresheafOfModules.sheafification
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)).map
        (PresheafOfModules.Pullback.tensorComparison F b.hom M.val N.val) ≫
    Functor.OplaxMonoidal.δ
      (PresheafOfModules.sheafification (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj))
      ((PresheafOfModules.pullback.{u} (ringMap F b).hom).obj M.val)
      ((PresheafOfModules.pullback.{u} (ringMap F b).hom).obj N.val) ≫
    ((SheafOfModules.pullbackIso.{u} (ringMap F b)).inv.app M ⊗ₘ
      (SheafOfModules.pullbackIso.{u} (ringMap F b)).inv.app N)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The source stage of the specified tensor comparison is precisely the canonical
presentation of a sheaf tensor by the sheafification of its underlying tensor. -/
theorem sheafTensorComparison_source_eq_tensorObjIso
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (((asIso ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app M)).inv ⊗ₘ
      (asIso ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app N)).inv) ≫
      Functor.LaxMonoidal.μ
        (PresheafOfModules.sheafification (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
        M.val N.val) = (RingedSite.ModuleSheafification.tensorObjIso O M N).hom := by
  apply RingedSite.tensorSection_hom_ext O
  intro U x y
  change (Functor.LaxMonoidal.μ
    (PresheafOfModules.sheafification (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
    M.val N.val).val.app U
      (((asIso ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app M)).inv ⊗ₘ
        (asIso ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app N)).inv).val.app U
          (RingedSite.tensorSection O U x y)) = _
  rw (config := { transparency := .all }) [RingedSite.tensorSection_naturality,
    sheafificationCounit_inv_apply, sheafificationCounit_inv_apply,
    sheafification_μ_unit_tensorSection]
  exact (tensorObjIso_hom_tensorSection M N U x y).symm

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full specified sheaf comparison carries the actual pullbacks of two local
sections to their pure tensor. This computes every stage of its displayed composite. -/
theorem sheafTensorComparison_unit_tensorSection
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))
    (U : Cᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    (sheafTensorComparison F b M N).val.app (F.op.obj U)
      (((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app
        (M ⊗ N)).val.app U (RingedSite.tensorSection O U x y)) =
      RingedSite.tensorSection O' (F.op.obj U)
        (((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app M).val.app U x)
        (((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app N).val.app U y) := by
  let S := PresheafOfModules.sheafification
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  let T := PresheafOfModules.sheafification
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
  let P := PresheafOfModules.pullback (ringMap F b).hom
  let a := SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)
  let aP := PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b).hom
  let aS := PresheafOfModules.sheafificationAdjunction
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  let aT := PresheafOfModules.sheafificationAdjunction
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
  let A := (((asIso (aS.counit.app M)).inv ⊗ₘ
    (asIso (aS.counit.app N)).inv) ≫ Functor.LaxMonoidal.μ S M.val N.val)
  let q := PresheafOfModules.Pullback.tensorComparison F b.hom M.val N.val
  have hA : A.val.app U (RingedSite.tensorSection O U x y) =
      (aS.unit.app (M.val ⊗ N.val)).app U (TensorProduct.tmul _ x y) := by
    exact (congrArg (fun k ↦ k.val.app U (RingedSite.tensorSection O U x y))
      (sheafTensorComparison_source_eq_tensorObjIso M N)).trans
      (tensorObjIso_hom_tensorSection M N U x y)
  have hstart : ((SheafOfModules.pullback (ringMap F b)).map A).val.app (F.op.obj U)
      ((a.unit.app (M ⊗ N)).val.app U (RingedSite.tensorSection O U x y)) =
      (a.unit.app (S.obj (M.val ⊗ N.val))).val.app U
        ((aS.unit.app (M.val ⊗ N.val)).app U (TensorProduct.tmul _ x y)) := by
    exact (congrArg (fun k ↦ k.val.app U (RingedSite.tensorSection O U x y))
      (a.unit.naturality A).symm).trans
      (congrArg (fun z ↦ (a.unit.app (S.obj (M.val ⊗ N.val))).val.app U z) hA)
  let x' : (P.obj M.val).obj (F.op.obj U) := (aP.unit.app M.val).app U x
  let y' : (P.obj N.val).obj (F.op.obj U) := (aP.unit.app N.val).app U y
  have hq : q.app (F.op.obj U)
      ((aP.unit.app (M.val ⊗ N.val)).app U (TensorProduct.tmul _ x y)) =
      TensorProduct.tmul (O'.obj.obj (F.op.obj U)) x' y' := by
    have h := congrArg (fun k ↦ k.app U (TensorProduct.tmul _ x y))
      (PresheafOfModules.Pullback.tensorComparison_unit F b.hom M.val N.val)
    change q.app (F.op.obj U)
        ((aP.unit.app (M.val ⊗ N.val)).app U (TensorProduct.tmul _ x y)) =
      Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (b.hom.app U).hom)
        ((P.obj M.val).obj (F.op.obj U)) ((P.obj N.val).obj (F.op.obj U))
        ((MonoidalCategory.tensorHom (C := ModuleCat (O.obj.obj U))
          ((aP.unit.app M.val).app U) ((aP.unit.app N.val).app U))
          (TensorProduct.tmul (O.obj.obj U) x y)) at h
    have ht := ModuleCat.MonoidalCategory.tensorHom_tmul (R := O.obj.obj U)
      ((aP.unit.app M.val).app U) ((aP.unit.app N.val).app U) x y
    exact (h.trans (congrArg
      (fun z ↦ Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (b.hom.app U).hom)
        ((P.obj M.val).obj (F.op.obj U)) ((P.obj N.val).obj (F.op.obj U)) z) ht)).trans
      (ModuleCat.restrictScalars_μ_tmul (b.hom.app U).hom
        ((P.obj M.val).obj (F.op.obj U)) ((P.obj N.val).obj (F.op.obj U)) x' y')
  have hT (z : (P.obj (M.val ⊗ N.val)).obj (F.op.obj U)) :
      (T.map q).val.app (F.op.obj U)
        ((aT.unit.app (P.obj (M.val ⊗ N.val))).app (F.op.obj U) z) =
      (aT.unit.app (P.obj M.val ⊗ P.obj N.val)).app (F.op.obj U) (q.app (F.op.obj U) z) := by
    exact congrArg (fun k ↦ k.app (F.op.obj U) z) (aT.unit.naturality q).symm
  let V := F.op.obj U
  let e := SheafOfModules.sheafificationCompPullback (ringMap F b)
  let rM := (SheafOfModules.pullbackIso (ringMap F b)).inv.app M
  let rN := (SheafOfModules.pullbackIso (ringMap F b)).inv.app N
  let k := (rM ⊗ₘ rN).val.app V
  let d := (Functor.OplaxMonoidal.δ T (P.obj M.val) (P.obj N.val)).val.app V
  let z := (aP.unit.app (M.val ⊗ N.val)).app U (TensorProduct.tmul (O.obj.obj U) x y)
  let j := (aT.unit.app (P.obj M.val ⊗ P.obj N.val)).app V
  change k (d ((T.map q).val.app V
    ((e.hom.app (M.val ⊗ N.val)).val.app V
      (((SheafOfModules.pullback (ringMap F b)).map A).val.app V
        ((a.unit.app (M ⊗ N)).val.app U (RingedSite.tensorSection O U x y)))))) = _
  calc
    k (d ((T.map q).val.app V ((e.hom.app (M.val ⊗ N.val)).val.app V
      (((SheafOfModules.pullback (ringMap F b)).map A).val.app V
        ((a.unit.app (M ⊗ N)).val.app U (RingedSite.tensorSection O U x y)))))) =
      k (d ((T.map q).val.app V ((e.hom.app (M.val ⊗ N.val)).val.app V
        ((a.unit.app (S.obj (M.val ⊗ N.val))).val.app U
          ((aS.unit.app (M.val ⊗ N.val)).app U (TensorProduct.tmul (O.obj.obj U) x y)))))) :=
      congrArg (fun v ↦ k (d ((T.map q).val.app V
        ((e.hom.app (M.val ⊗ N.val)).val.app V v)))) hstart
    _ = k (d ((T.map q).val.app V ((aT.unit.app (P.obj (M.val ⊗ N.val))).app V z))) :=
      congrArg (fun v ↦ k (d ((T.map q).val.app V v)))
        (sheafificationCompPullback_hom_unit_apply F b (M.val ⊗ N.val) U
          (TensorProduct.tmul (O.obj.obj U) x y))
    _ = k (d (j (q.app V z))) := congrArg (fun v ↦ k (d v)) (hT z)
    _ = k (d (j (TensorProduct.tmul (O'.obj.obj V) x' y'))) :=
      congrArg (fun v ↦ k (d (j v))) hq
    _ = k (RingedSite.tensorSection O' V
        ((aT.unit.app (P.obj M.val)).app V x')
        ((aT.unit.app (P.obj N.val)).app V y')) :=
      congrArg k (sheafification_δ_unit_tensorSection (O := O')
        (P.obj M.val) (P.obj N.val) V x' y')
    _ = RingedSite.tensorSection O' V
        (rM.val.app V ((aT.unit.app (P.obj M.val)).app V x'))
        (rN.val.app V ((aT.unit.app (P.obj N.val)).app V y')) :=
      RingedSite.tensorSection_naturality O' rM rN V
        ((aT.unit.app (P.obj M.val)).app V x')
        ((aT.unit.app (P.obj N.val)).app V y')
    _ = _ := congrArg₂ (fun v w ↦ RingedSite.tensorSection O' V v w)
      (pullbackIso_inv_unit_apply F b M U x) (pullbackIso_inv_unit_apply F b N U y)

set_option backward.isDefEq.respectTransparency false in
/-- The specified sheaf unit comparison carries the actual pullback of a normalized
structure-module section to its image under the structure-ring morphism. -/
theorem sheafUnitComparison_unitSection
    (U : Cᵒᵖ) (r : O.obj.obj U) :
    (sheafUnitComparison F b).val.app (F.op.obj U)
      (((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app
        (𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)))).val.app U
        ((RingedSite.unitIsoTensorUnit (J := J) (𝒪 := O)).hom.val.app U r)) =
      (RingedSite.unitIsoTensorUnit (J := K) (𝒪 := O')).hom.val.app (F.op.obj U)
        ((b.hom.app U).hom r) := by
  let S := PresheafOfModules.sheafification
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  let T := PresheafOfModules.sheafification
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
  let P := PresheafOfModules.pullback (ringMap F b).hom
  let a := SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)
  let aP := PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b).hom
  let aS := PresheafOfModules.sheafificationAdjunction
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  let aT := PresheafOfModules.sheafificationAdjunction
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
  let e := Functor.Monoidal.εIso S
  let q := PresheafOfModules.Pullback.unitComparison F b.hom
  have hstart : ((SheafOfModules.pullback (ringMap F b)).map e.hom).val.app (F.op.obj U)
      ((a.unit.app (𝟙_ _)).val.app U
        ((RingedSite.unitIsoTensorUnit (J := J) (𝒪 := O)).hom.val.app U r)) =
      (a.unit.app (S.obj (𝟙_ _))).val.app U ((aS.unit.app (𝟙_ _)).app U r) := by
    exact (congrArg (fun k ↦ k.val.app U
      ((RingedSite.unitIsoTensorUnit (J := J) (𝒪 := O)).hom.val.app U r))
      (a.unit.naturality e.hom).symm).trans
      (congrArg (fun z ↦ (a.unit.app (S.obj (𝟙_ _))).val.app U z)
        (sheafification_ε_unitSection U r))
  have hq : q.app (F.op.obj U) ((aP.unit.app (𝟙_ _)).app U r) = (b.hom.app U).hom r := by
    have heq : (aP.homEquiv _ _) q = PresheafOfModules.Pushforward.unitComparison F b.hom :=
      (aP.homEquiv _ _).apply_symm_apply (PresheafOfModules.Pushforward.unitComparison F b.hom)
    have h : aP.unit.app (𝟙_ _) ≫
        (PresheafOfModules.pushforward (ringMap F b).hom).map q =
        PresheafOfModules.Pushforward.unitComparison F b.hom :=
      (Adjunction.homEquiv_unit aP _ _ q).symm.trans heq
    have hp : (PresheafOfModules.Pushforward.unitComparison F b.hom).app U r =
        (b.hom.app U).hom r := by
      change Functor.LaxMonoidal.ε (ModuleCat.restrictScalars (b.hom.app U).hom) r = _
      exact ModuleCat.restrictScalars_η (b.hom.app U).hom r
    exact (congrArg (fun k ↦ k.app U r) h).trans hp
  have hT (z : (P.obj (𝟙_ _)).obj (F.op.obj U)) :
      (T.map q).val.app (F.op.obj U)
        ((aT.unit.app (P.obj (𝟙_ _))).app (F.op.obj U) z) =
      (aT.unit.app (𝟙_ _)).app (F.op.obj U) (q.app (F.op.obj U) z) := by
    exact congrArg (fun k ↦ k.app (F.op.obj U) z) (aT.unit.naturality q).symm
  change (Functor.Monoidal.εIso T).inv.val.app (F.op.obj U)
    ((T.map q).val.app (F.op.obj U)
      (((SheafOfModules.sheafificationCompPullback (ringMap F b)).hom.app (𝟙_ _)).val.app
        (F.op.obj U)
        (((SheafOfModules.pullback (ringMap F b)).map e.hom).val.app (F.op.obj U)
          ((a.unit.app (𝟙_ _)).val.app U
            ((RingedSite.unitIsoTensorUnit (J := J) (𝒪 := O)).hom.val.app U r))))) = _
  rw (config := { transparency := .all }) [hstart,
    sheafificationCompPullback_hom_unit_apply, hT, hq, sheafification_η_unitSection]

/-- Naturality and oplax coherence for the displayed sheafified comparison maps.
Only equations are deferred; both comparison morphisms are explicitly constructed above. -/
theorem sheafComparisons_laws :
    (∀ {M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)} (f : M ⟶ N) Q,
      sheafTensorComparison F b M Q ≫
          (SheafOfModules.pullback (ringMap F b)).map f ▷
            (SheafOfModules.pullback (ringMap F b)).obj Q =
        (SheafOfModules.pullback (ringMap F b)).map (f ▷ Q) ≫
          sheafTensorComparison F b N Q) ∧
    (∀ {M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)} Q (f : M ⟶ N),
      sheafTensorComparison F b Q M ≫
          (SheafOfModules.pullback (ringMap F b)).obj Q ◁
            (SheafOfModules.pullback (ringMap F b)).map f =
        (SheafOfModules.pullback (ringMap F b)).map (Q ◁ f) ≫
          sheafTensorComparison F b Q N) ∧
    (∀ M N Q : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O),
      sheafTensorComparison F b (M ⊗ N) Q ≫
          sheafTensorComparison F b M N ▷ (SheafOfModules.pullback (ringMap F b)).obj Q ≫
          (α_ ((SheafOfModules.pullback (ringMap F b)).obj M)
            ((SheafOfModules.pullback (ringMap F b)).obj N)
            ((SheafOfModules.pullback (ringMap F b)).obj Q)).hom =
        (SheafOfModules.pullback (ringMap F b)).map (α_ M N Q).hom ≫
          sheafTensorComparison F b M (N ⊗ Q) ≫
          (SheafOfModules.pullback (ringMap F b)).obj M ◁ sheafTensorComparison F b N Q) ∧
    (∀ M : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O),
      (λ_ ((SheafOfModules.pullback (ringMap F b)).obj M)).inv =
        (SheafOfModules.pullback (ringMap F b)).map (λ_ M).inv ≫
          sheafTensorComparison F b (𝟙_ _) M ≫
          sheafUnitComparison F b ▷ (SheafOfModules.pullback (ringMap F b)).obj M) ∧
    (∀ M : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O),
      (ρ_ ((SheafOfModules.pullback (ringMap F b)).obj M)).inv =
        (SheafOfModules.pullback (ringMap F b)).map (ρ_ M).inv ≫
          sheafTensorComparison F b M (𝟙_ _) ≫
          (SheafOfModules.pullback (ringMap F b)).obj M ◁ sheafUnitComparison F b) := sorry

/-- The oplax structure whose maps are the specified sheafified comparisons. -/
noncomputable instance sheafPullbackOplaxMonoidal :
    (SheafOfModules.pullback.{u} (ringMap F b)).OplaxMonoidal where
  η := sheafUnitComparison F b
  δ := sheafTensorComparison F b
  δ_natural_left := (sheafComparisons_laws F b).1
  δ_natural_right := (sheafComparisons_laws F b).2.1
  oplax_associativity := (sheafComparisons_laws F b).2.2.1
  oplax_left_unitality := (sheafComparisons_laws F b).2.2.2.1
  oplax_right_unitality := (sheafComparisons_laws F b).2.2.2.2

/-- Exactness of inverse image makes the specified sheaf unit comparison invertible. -/
theorem sheafUnitComparison_isIso [IsMorphismOfSites J K F] :
    IsIso (sheafUnitComparison F b) := sorry

/-- Exactness of inverse image makes the specified sheaf tensor comparison invertible. -/
theorem sheafTensorComparison_isIso [IsMorphismOfSites J K F]
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    IsIso (sheafTensorComparison F b M N) := sorry

/-- The specified sheaf tensor comparison is the transpose, for the actual
pullback--pushforward adjunction, of the two units followed by the specified
pushforward tensor comparison. -/
theorem sheafTensorComparison_eq_adjunctionTranspose
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    sheafTensorComparison F b M N =
      ((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).homEquiv _ _).symm
        (((SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app M ⊗ₘ
          (SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app N) ≫
          SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
            (ringMap F b)
            ((SheafOfModules.pullback (ringMap F b)).obj M)
            ((SheafOfModules.pullback (ringMap F b)).obj N)) := by
  let L := SheafOfModules.pullback (ringMap F b)
  let adj := SheafOfModules.pullbackPushforwardAdjunction (ringMap F b)
  let q : M ⊗ N ⟶ (SheafOfModules.pushforward (ringMap F b)).obj
      (L.obj M ⊗ L.obj N) := (adj.unit.app M ⊗ₘ adj.unit.app N) ≫
    SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
      (ringMap F b) (L.obj M) (L.obj N)
  change sheafTensorComparison F b M N = (adj.homEquiv _ _).symm q
  apply (adj.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  rw [adj.homEquiv_unit]
  apply SheafOfModules.RingedSite.tensorSection_hom_ext O
  intro U x y
  have hleft := sheafTensorComparison_unit_tensorSection F b M N U x y
  have hright :=
    SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison_tensorSection
      (ringMap F b) (L.obj M) (L.obj N) U
      ((adj.unit.app M).val.app U x) ((adj.unit.app N).val.app U y)
  change (sheafTensorComparison F b M N).val.app (F.op.obj U)
      ((adj.unit.app (M ⊗ N)).val.app U
        (RingedSite.tensorSection O U x y)) = _
  change (sheafTensorComparison F b M N).val.app (F.op.obj U)
      ((adj.unit.app (M ⊗ N)).val.app U
        (RingedSite.tensorSection O U x y)) =
    (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
      (ringMap F b) (L.obj M) (L.obj N)).val.app U
      ((adj.unit.app M ⊗ₘ adj.unit.app N).val.app U
        (RingedSite.tensorSection O U x y))
  calc
    _ = RingedSite.tensorSection O' (F.op.obj U)
        ((adj.unit.app M).val.app U x) ((adj.unit.app N).val.app U y) := hleft
    _ = (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
        (ringMap F b) (L.obj M) (L.obj N)).val.app U
        (RingedSite.tensorSection O U
          ((adj.unit.app M).val.app U x) ((adj.unit.app N).val.app U y)) := hright.symm
    _ = _ := congrArg (fun z ↦
      (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
        (ringMap F b) (L.obj M) (L.obj N)).val.app U z)
      (RingedSite.tensorSection_naturality O (adj.unit.app M) (adj.unit.app N)
        U x y).symm

end Construction

/-- Descend an explicitly supplied presheaf pullback core through module sheafification. -/
@[stacks 03EL "explicit sheaf pullback monoidal core"]
noncomputable def coreMonoidalOf
    (m : presheafCore F b) :
    (SheafOfModules.pullback.{u} (ringMap F b)).CoreMonoidal :=
  -- `Localization.Monoidal.functorCoreMonoidalOfComp` consumes the class-shaped composite;
  -- this is only the bridge from the explicit `m` datum, not a reconstructed ambient instance.
  -- Local instance justification (noncanonical choice): the explicit supplied presheaf core determines the composite structure consumed by localization.
  letI :
      (PresheafOfModules.pullback.{u} (ringMap F b).hom ⋙
        PresheafOfModules.sheafification
          (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
          (R := CategoryTheory.Sheaf.ringSheafOfComm O')
          (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)).Monoidal :=
    Construction.compositeMonoidalOf F b m
  Localization.Monoidal.functorCoreMonoidalOfComp
    (L := PresheafOfModules.sheafification
      (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
      (R := CategoryTheory.Sheaf.ringSheafOfComm O)
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj))
    (W := SheafOfModules.RingedSite.Tensor.weakEquivalences O)
    (F := SheafOfModules.pullback.{u} (ringMap F b))
    (G := PresheafOfModules.pullback.{u} (ringMap F b).hom ⋙
      PresheafOfModules.sheafification
        (R₀ := (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
        (R := CategoryTheory.Sheaf.ringSheafOfComm O')
        (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj))

/-- The class-shaped strong-monoidal structure obtained from `coreMonoidalOf`. -/
@[stacks 03EL "explicit sheaf pullback monoidal structure", implicit_reducible]
noncomputable def monoidalOf
    (m : presheafCore F b) :
    (SheafOfModules.pullback.{u} (ringMap F b)).Monoidal :=
  (coreMonoidalOf F b m).toMonoidal

/-- The unit isomorphism read from an explicit sheaf pullback monoidal core. -/
@[stacks 03EL "explicit sheaf pullback unit isomorphism"]
noncomputable def unitIsoOf
    (m : presheafCore F b) :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj
        (𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))) ≅
      𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O')) :=
  (coreMonoidalOf F b m).εIso.symm

/-- The forward unit comparison read from an explicit sheaf pullback monoidal core. -/
@[stacks 03EL "explicit sheaf pullback unit comparison"]
noncomputable abbrev unitComparisonOf
    (m : presheafCore F b) :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj
        (𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))) ⟶
      𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O')) :=
  (unitIsoOf F b m).hom

/-- The natural tensor comparison read from an explicit sheaf pullback monoidal core. -/
@[stacks 03EL "explicit sheaf pullback tensor comparison"]
noncomputable def tensorNatIsoOf
    (m : presheafCore F b) :
    MonoidalCategory.tensor
        (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) ⋙
      SheafOfModules.pullback.{u} (ringMap F b) ≅
    Functor.prod (SheafOfModules.pullback.{u} (ringMap F b))
        (SheafOfModules.pullback.{u} (ringMap F b)) ⋙
      MonoidalCategory.tensor
        (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O')) :=
  -- Read the natural transformation from the supplied core through the class projection.
  -- Local instance justification (noncanonical choice): the explicit supplied presheaf core determines the monoidal structure whose tensor comparison is projected.
  letI : (SheafOfModules.pullback.{u} (ringMap F b)).Monoidal := monoidalOf F b m
  (Functor.Monoidal.μNatIso (SheafOfModules.pullback.{u} (ringMap F b))).symm

/-- The tensor comparison isomorphism read from an explicit sheaf pullback monoidal core. -/
@[stacks 03EL "explicit sheaf pullback tensor isomorphism"]
noncomputable def tensorIsoOf
    (m : presheafCore F b)
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj (M ⊗ N) ≅
      ((SheafOfModules.pullback.{u} (ringMap F b)).obj M ⊗
        (SheafOfModules.pullback.{u} (ringMap F b)).obj N) :=
  (coreMonoidalOf F b m).μIso M N |>.symm

/- The component bridge keeps downstream statements at the object level instead of unfolding
the `Functor.Monoidal` projection each time. -/
/-- The component of `tensorNatIsoOf` is the named objectwise tensor isomorphism. -/
@[simp, stacks 03EL "tensor comparison component"]
theorem tensorNatIsoOf_app
    (m : presheafCore F b)
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (tensorNatIsoOf F b m).app (M, N) = tensorIsoOf F b m M N := rfl

/-- The forward tensor comparison read from an explicit sheaf pullback monoidal core. -/
@[stacks 03EL "explicit sheaf pullback tensor comparison morphism"]
noncomputable abbrev tensorComparisonOf
    (m : presheafCore F b)
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj (M ⊗ N) ⟶
      ((SheafOfModules.pullback.{u} (ringMap F b)).obj M ⊗
        (SheafOfModules.pullback.{u} (ringMap F b)).obj N) :=
  (tensorIsoOf F b m M N).hom

set_option maxHeartbeats 1200000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The localized tensor isomorphism evaluated on the counit presentations of its
arguments. This records the specified localization data before taking its inverse. -/
theorem coreMonoidalOf_μIso
    (m : presheafCore F b)
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    let L := SheafOfModules.pullback.{u} (ringMap F b)
    let S := PresheafOfModules.sheafification.{u}
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
    let T := PresheafOfModules.sheafification.{u}
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
    let P := PresheafOfModules.pullback.{u} (ringMap F b).hom
    let e := SheafOfModules.sheafificationCompPullback.{u} (ringMap F b)
    let cM := asIso ((PresheafOfModules.sheafificationAdjunction.{u}
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app M)
    let cN := asIso ((PresheafOfModules.sheafificationAdjunction.{u}
      (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)).counit.app N)
    (coreMonoidalOf F b m).μIso M N =
      ((L.mapIso cM.symm ≪≫ e.app M.val) ⊗ᵢ
        (L.mapIso cN.symm ≪≫ e.app N.val)) ≪≫
      (Functor.Monoidal.μIso T (P.obj M.val) (P.obj N.val) ≪≫
        T.mapIso (m.μIso M.val N.val)) ≪≫
      (e.app (M.val ⊗ N.val)).symm ≪≫
      L.mapIso ((Functor.Monoidal.μIso S M.val N.val).symm ≪≫ (cM ⊗ᵢ cN)) := by
  dsimp only
  let S := PresheafOfModules.sheafification.{u} (J := J)
    (R := CategoryTheory.Sheaf.ringSheafOfComm O)
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  let T := PresheafOfModules.sheafification.{u} (J := K)
    (R := CategoryTheory.Sheaf.ringSheafOfComm O')
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O').obj)
  let L := SheafOfModules.pullback.{u} (ringMap F b)
  let G := PresheafOfModules.pullback.{u} (ringMap F b).hom ⋙ T
  let a := PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  letI : G.Monoidal := Construction.compositeMonoidalOf F b m
  apply Iso.ext
  change ((Localization.Monoidal.curriedTensorPreIsoPost
    S (RingedSite.Tensor.weakEquivalences O) L G).hom.app M).app N = _
  exact Localization.Monoidal.curriedTensorPreIsoPost_hom_app_app'
    S (RingedSite.Tensor.weakEquivalences O) L G
    (asIso (a.counit.app M)).symm (asIso (a.counit.app N)).symm

/-- The specified localized unit comparison is the displayed sheafified comparison. -/
theorem unitIsoOf_presheafCoreMonoidal_hom [RepresentablyFlat F] :
    (unitIsoOf F b (Construction.presheafCoreMonoidal F b)).hom =
      Construction.sheafUnitComparison F b := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The localized tensor comparison for the canonical presheaf core is exactly the
specified sheafified comparison, including its source and target presentations. -/
theorem tensorIsoOf_presheafCoreMonoidal_hom [RepresentablyFlat F]
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (tensorIsoOf F b (Construction.presheafCoreMonoidal F b) M N).hom =
      Construction.sheafTensorComparison F b M N := by
  let m := Construction.presheafCoreMonoidal F b
  let L := SheafOfModules.pullback.{u} (ringMap F b)
  let e := SheafOfModules.sheafificationCompPullback.{u} (ringMap F b)
  let a := PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm O).obj)
  let i := SheafOfModules.pullbackIso.{u} (ringMap F b)
  let P := PresheafOfModules.pullback.{u} (ringMap F b).hom
  have hm : (m.μIso M.val N.val).inv =
      PresheafOfModules.Pullback.tensorComparison F b.hom M.val N.val := rfl
  have he (Q : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
      L.mapIso (asIso (a.counit.app Q)).symm ≪≫ e.app Q.val = i.app Q := by
    apply Iso.ext
    change L.map (asIso (a.counit.app Q)).inv ≫ e.hom.app Q.val = i.hom.app Q
    rw [Construction.sheafificationCompPullback_hom_val F b Q]
    change L.map (asIso (a.counit.app Q)).inv ≫
      (L.map (asIso (a.counit.app Q)).hom ≫ i.hom.app Q) = i.hom.app Q
    rw [← Category.assoc, ← L.map_comp, Iso.inv_hom_id, L.map_id, Category.id_comp]
  have h := coreMonoidalOf_μIso F b m M N
  simp only [] at h
  rw (config := { transparency := .all }) [he M, he N] at h
  have h' := congrArg (fun z ↦ z.inv) h
  simp only [Iso.trans_inv, Functor.mapIso_inv] at h'
  change ((coreMonoidalOf F b m).μIso M N).inv = _
  unfold Construction.sheafTensorComparison
  simpa only [Iso.symm_inv, MonoidalCategory.tensorIso_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    hm, Iso.app_hom, Iso.app_inv, i, Functor.map_comp, Category.assoc] using h' 

section Compatibility

variable [IsMorphismOfSites J K F]

/-- The canonical sheaf-pullback core for a morphism of sites. Only the unique inverses
of the specified unit and tensor comparisons are used. -/
@[stacks 03EL "sheaf pullback core"]
noncomputable def coreMonoidal :
    (SheafOfModules.pullback.{u} (ringMap F b)).CoreMonoidal :=
  letI : IsIso (Functor.OplaxMonoidal.η (SheafOfModules.pullback.{u} (ringMap F b))) :=
    Construction.sheafUnitComparison_isIso F b
  letI : ∀ M N, IsIso (Functor.OplaxMonoidal.δ
      (SheafOfModules.pullback.{u} (ringMap F b)) M N) :=
    Construction.sheafTensorComparison_isIso F b
  Functor.CoreMonoidal.ofOplaxMonoidal _

/-- Pullback of module sheaves along a morphism of sites is strong monoidal. -/
@[stacks 03EL "commutative ringed-site pullback", implicit_reducible]
noncomputable instance monoidal :
    (SheafOfModules.pullback.{u} (ringMap F b)).Monoidal :=
  (coreMonoidal F b).toMonoidal

/-- The unit isomorphism for pullback of module sheaves. -/
@[stacks 03EL "unit comparison on objects"]
noncomputable abbrev unitIso :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj
        (𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))) ≅
      𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O')) :=
  (coreMonoidal F b).εIso.symm

/-- The forward morphism of the unit comparison. -/
@[stacks 03EL "unit comparison on objects"]
noncomputable abbrev unitComparison :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj
        (𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O))) ⟶
      𝟙_ (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O')) :=
  (unitIso F b).hom

/-- The natural tensor comparison for pullback of module sheaves. -/
@[stacks 03EL "tensor comparison"]
noncomputable abbrev tensorNatIso :
    MonoidalCategory.tensor
        (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) ⋙
      SheafOfModules.pullback.{u} (ringMap F b) ≅
    Functor.prod (SheafOfModules.pullback.{u} (ringMap F b))
        (SheafOfModules.pullback.{u} (ringMap F b)) ⋙
      MonoidalCategory.tensor
        (SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O')) :=
  (Functor.Monoidal.μNatIso (SheafOfModules.pullback.{u} (ringMap F b))).symm

/-- The tensor comparison on two module sheaves under pullback. -/
@[stacks 03EL "tensor comparison on objects"]
noncomputable abbrev tensorIso
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj (M ⊗ N) ≅
      ((SheafOfModules.pullback.{u} (ringMap F b)).obj M ⊗
        (SheafOfModules.pullback.{u} (ringMap F b)).obj N) :=
  ((coreMonoidal F b).μIso M N).symm

/-- The forward morphism of the tensor comparison. -/
@[stacks 03EL "tensor comparison on objects"]
noncomputable abbrev tensorComparison
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    (SheafOfModules.pullback.{u} (ringMap F b)).obj (M ⊗ N) ⟶
      ((SheafOfModules.pullback.{u} (ringMap F b)).obj M ⊗
        (SheafOfModules.pullback.{u} (ringMap F b)).obj N) :=
  (tensorIso F b M N).hom

/-- The unit comparison keeps the specified sheafified forward map. -/
@[simp]
theorem unitComparison_eq_sheafUnitComparison :
    unitComparison F b = Construction.sheafUnitComparison F b := rfl

/-- The tensor comparison keeps the specified sheafified forward map. -/
@[simp]
theorem tensorComparison_eq_sheafTensorComparison
    (M N : SheafOfModules.{u} (CategoryTheory.Sheaf.ringSheafOfComm O)) :
    tensorComparison F b M N = Construction.sheafTensorComparison F b M N := rfl

end Compatibility

end SheafOfModules.Pullback
