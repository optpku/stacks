module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Restriction

/-!
# Tensor comparison for tensor-and-sheafification scalar extension

The sectionwise base-change maps descend through the existing module
sheafification. The lifting comparison uses the two actual adjunctions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped ChangeOfRings

noncomputable section

universe c v w

namespace SheafOfModules.TensorScalarExtension.Commutative

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {R R' : Sheaf J CommRingCat.{w}} (α : R ⟶ R')

abbrev sourceRing := Sheaf.ringSheafOfComm R
abbrev targetRing := Sheaf.ringSheafOfComm R'

/-- The original ring map in the canonical underlying ring presentation. -/
abbrev scalarMap : sourceRing (R := R) ⟶ targetRing (R' := R') :=
  Sheaf.ringSheafOfCommMap α

/-- Commutativity in the underlying ring-sheaf presentation uses the original operations. -/
theorem source_mul_comm (U : Cᵒᵖ) (x y : (sourceRing (R := R)).obj.obj U) :
    x * y = y * x := by
  exact @mul_comm (R.obj.obj U) inferInstance x y

/-- The target underlying ring sheaf retains commutativity. -/
theorem target_mul_comm (U : Cᵒᵖ) (x y : (targetRing (R' := R')).obj.obj U) :
    x * y = y * x := by
  exact @mul_comm (R'.obj.obj U) inferInstance x y

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The specified tensor-and-sheafification functor on commutative coefficients. -/
abbrev scalarExtension := functor (scalarMap α)
  (source_mul_comm (R := R)) (target_mul_comm (R' := R'))

local instance sourceMonoidal :
    MonoidalCategory (SheafOfModules.{w} (sourceRing (R := R))) :=
  SheafOfModules.RingedSite.moduleMonoidalCategory R

local instance targetMonoidal :
    MonoidalCategory (SheafOfModules.{w} (targetRing (R' := R'))) :=
  SheafOfModules.RingedSite.moduleMonoidalCategory R'

local instance sourcePresheafMonoidal :
    MonoidalCategory (PresheafOfModules.{w} (sourceRing (R := R)).obj) :=
  PresheafOfModules.monoidalCategory (R := R.obj)

local instance targetPresheafMonoidal :
    MonoidalCategory (PresheafOfModules.{w} (targetRing (R' := R')).obj) :=
  PresheafOfModules.monoidalCategory (R := R'.obj)

/-- On sections, the actual scalar-extension unit is the sheafification of `1 ⊗ m`. -/
theorem unit_app (M : SheafOfModules.{w} (sourceRing (R := R)))
    (U : Cᵒᵖ) (m : M.val.obj U) :
    ((adjunction (scalarMap α) (source_mul_comm (R := R))
        (target_mul_comm (R' := R'))).unit.app M).val.app U m =
      (SheafOfModules.RingedSite.moduleSheafificationUnitToVal R'
        ((PresheafOfModules.SameSiteTensorExtension.functor α.hom).obj M.val)).app U
          ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U, (α.hom.app U).hom] m) := by
  rfl

/-- Both composites are the specified left adjoints of the same
forget-and-restrict functor. -/
def sheafificationCompIso :
    PresheafOfModules.sheafification (R₀ := (sourceRing (R := R)).obj)
        (𝟙 (sourceRing (R := R)).obj) ⋙ scalarExtension α ≅
      PresheafOfModules.SameSiteTensorExtension.functor α.hom ⋙
        PresheafOfModules.sheafification (R₀ := (targetRing (R' := R')).obj)
          (𝟙 (targetRing (R' := R')).obj) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 (sourceRing (R := R)).obj)).comp
      (adjunction (scalarMap α) (source_mul_comm (R := R)) (target_mul_comm (R' := R')))).leftAdjointUniq
    ((PresheafOfModules.SameSiteTensorExtension.adjunction α.hom).comp
      (PresheafOfModules.sheafificationAdjunction (𝟙 (targetRing (R' := R')).obj)))

/-- The descent comparison preserves the units of the two actual composite
adjunctions. This fixes the normalization of scalar extension after sheafification. -/
theorem sheafificationCompIso_unit
    (P : PresheafOfModules.{w} (sourceRing (R := R)).obj) :
    let a := (PresheafOfModules.sheafificationAdjunction
      (𝟙 (sourceRing (R := R)).obj)).comp
        (adjunction (scalarMap α) (source_mul_comm (R := R))
          (target_mul_comm (R' := R')))
    let b := (PresheafOfModules.SameSiteTensorExtension.adjunction α.hom).comp
      (PresheafOfModules.sheafificationAdjunction (𝟙 (targetRing (R' := R')).obj))
    a.unit.app P ≫ (SheafOfModules.restrictScalars (scalarMap α) ⋙
      (SheafOfModules.forget (sourceRing (R := R)) ⋙
        PresheafOfModules.restrictScalars (𝟙 (sourceRing (R := R)).obj))).map ((sheafificationCompIso α).hom.app P) =
      b.unit.app P := by
  exact Adjunction.unit_leftAdjointUniq_hom_app _ _ P

/-- The explicit presheaf tensor maps followed by actual sheafification. -/
@[implicit_reducible]
def compositeMonoidal :
    (PresheafOfModules.SameSiteTensorExtension.functor α.hom ⋙
      PresheafOfModules.sheafification (R₀ := (targetRing (R' := R')).obj)
        (𝟙 (targetRing (R' := R')).obj)).Monoidal :=
  @Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _
    (PresheafOfModules.SameSiteTensorExtension.functor α.hom)
    (PresheafOfModules.sheafification (R₀ := (targetRing (R' := R')).obj)
      (𝟙 (targetRing (R' := R')).obj))
    (PresheafOfModules.SameSiteTensorExtension.coreMonoidal α.hom).toMonoidal
    (SheafOfModules.RingedSite.Tensor.sheafificationMonoidal R')

set_option backward.isDefEq.respectTransparency false in
/-- Descend the actual sectionwise strong-monoidal core to module sheaves. -/
def coreMonoidal : (scalarExtension α).CoreMonoidal := by
  let L := PresheafOfModules.sheafification (R₀ := (sourceRing (R := R)).obj)
    (𝟙 (sourceRing (R := R)).obj)
  let G := PresheafOfModules.SameSiteTensorExtension.functor α.hom ⋙
    PresheafOfModules.sheafification (R₀ := (targetRing (R' := R')).obj)
      (𝟙 (targetRing (R' := R')).obj)
  let W := SheafOfModules.RingedSite.Tensor.weakEquivalences R
  letI : L.Monoidal := SheafOfModules.RingedSite.Tensor.sheafificationMonoidal R
  letI : G.Monoidal := by
    change (PresheafOfModules.SameSiteTensorExtension.functor α.hom ⋙
      PresheafOfModules.sheafification (R₀ := (targetRing (R' := R')).obj)
        (𝟙 (targetRing (R' := R')).obj)).Monoidal
    exact compositeMonoidal α
  letI : Localization.Lifting L W G (scalarExtension α) := ⟨sheafificationCompIso α⟩
  exact Localization.Monoidal.functorCoreMonoidalOfComp L W (scalarExtension α) G

/-- The sheaf tensor comparison has both components supplied by descent of
actual sectionwise base-change maps. -/
def tensorIso (M N : SheafOfModules.{w} (sourceRing (R := R))) :
    (scalarExtension α).obj M ⊗ (scalarExtension α).obj N ≅
      (scalarExtension α).obj (M ⊗ N) :=
  (coreMonoidal α).μIso M N

open SheafOfModules.RingedSite
open scoped TensorProduct

section SheafificationLemmas
variable (R : Sheaf J CommRingCat.{w})
set_option backward.isDefEq.respectTransparency false in
/-- The sheafification unit commutes with the canonical tensor comparison. -/
private theorem sheafification_tensorSection (P Q : PresheafOfModules.{w} (ringSheaf J R).obj)
    (U : Cᵒᵖ) (m : P.obj U) (n : Q.obj U) :
    let S := moduleSheafification R
    ((Functor.Monoidal.μIso S P Q).hom.val.app U)
      (tensorSection R U
        ((moduleSheafificationUnitToVal R P).app U m)
        ((moduleSheafificationUnitToVal R Q).app U n)) =
      (moduleSheafificationUnitToVal R (P ⊗ Q)).app U (m ⊗ₜ[R.obj.obj U] n) := by
  let S := moduleSheafification R
  let V := SheafOfModules.forget (ringSheaf J R)
  let a := ModuleSheafification.sheafificationForgetAdjunction R
  letI : V.LaxMonoidal := a.rightAdjointLaxMonoidal
  have h := NatTrans.IsMonoidal.tensor (τ := a.unit) P Q
  exact (congrArg (fun f => f.app U (m ⊗ₜ[R.obj.obj U] n)) h).symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the canonical sheafification counit is the unit on sections. -/
private theorem sheafificationValIso_inv_apply (M : SheafOfModules.{w} (ringSheaf J R)) (U : Cᵒᵖ) (m : M.val.obj U) :
    ((moduleSheafificationValIso R M).inv.val.app U) m =
      (moduleSheafificationUnitToVal R M.val).app U m := by
  let a := ModuleSheafification.sheafificationForgetAdjunction R
  have ht := a.right_triangle_components M
  have hh := congrArg (fun f => f.app U m) ht
  change (moduleSheafificationValIso R M).hom.val.app U
    ((moduleSheafificationUnitToVal R M.val).app U m) = m at hh
  have he : (moduleSheafificationValIso R M).inv.val.app U
      ((moduleSheafificationValIso R M).hom.val.app U
        ((moduleSheafificationUnitToVal R M.val).app U m)) =
      (moduleSheafificationUnitToVal R M.val).app U m :=
    congrArg (fun k => k.val.app U
      ((moduleSheafificationUnitToVal R M.val).app U m))
        (moduleSheafificationValIso R M).hom_inv_id
  exact (congrArg ((moduleSheafificationValIso R M).inv.val.app U) hh).symm.trans he

/-- The reverse sheafification comparison distributes a unit pure tensor. -/
private theorem sheafification_tensorSection_inv
    (P Q : PresheafOfModules.{w} (ringSheaf J R).obj)
    (U : Cᵒᵖ) (m : P.obj U) (n : Q.obj U) :
    (Functor.Monoidal.μIso (moduleSheafification R) P Q).inv.val.app U
      ((moduleSheafificationUnitToVal R (P ⊗ Q)).app U (m ⊗ₜ[R.obj.obj U] n)) =
      tensorSection R U ((moduleSheafificationUnitToVal R P).app U m)
        ((moduleSheafificationUnitToVal R Q).app U n) := by
  rw [← sheafification_tensorSection R P Q U m n]
  exact congrArg (fun k => k.val.app U
    (tensorSection R U ((moduleSheafificationUnitToVal R P).app U m)
      ((moduleSheafificationUnitToVal R Q).app U n)))
        (Functor.Monoidal.μIso (moduleSheafification R) P Q).hom_inv_id

end SheafificationLemmas

/-- The descent comparison carries the scalar unit of a sheafified section to the sheafified tensor generator. -/
theorem sheafificationCompIso_unit_apply (P : PresheafOfModules.{w} (sourceRing (R := R)).obj)
    (U : Cᵒᵖ) (m : P.obj U) :
    ((sheafificationCompIso α).hom.app P).val.app U
      (((adjunction (scalarMap α) (source_mul_comm (R := R))
        (target_mul_comm (R' := R'))).unit.app ((moduleSheafification R).obj P)).val.app U
          ((moduleSheafificationUnitToVal R P).app U m)) =
    (moduleSheafificationUnitToVal R'
      ((PresheafOfModules.SameSiteTensorExtension.functor α.hom).obj P)).app U
        ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U, (α.hom.app U).hom] m) := by
  exact congrArg (fun f => f.app U m) (sheafificationCompIso_unit α P)

set_option backward.isDefEq.respectTransparency false in
/-- Compute the specified descended inverse using the canonical sheafification presentations. -/
private theorem tensorIso_inv_presentation (M N : SheafOfModules.{w} (sourceRing (R := R))) :
    let P := M.val
    let Q := N.val
    let e₁ := (moduleSheafificationValIso R M).symm
    let e₂ := (moduleSheafificationValIso R N).symm
    let S := moduleSheafification R
    let G := PresheafOfModules.SameSiteTensorExtension.functor α.hom ⋙
      moduleSheafification R'
    letI : S.Monoidal := Tensor.sheafificationMonoidal R
    letI : G.Monoidal := compositeMonoidal α
    (tensorIso α M N).inv =
      (scalarExtension α).map ((e₁.hom ⊗ₘ e₂.hom) ≫ (Functor.Monoidal.μIso S P Q).hom) ≫
        (sheafificationCompIso α).hom.app (P ⊗ Q) ≫
          (Functor.Monoidal.μIso G P Q).inv ≫
            (((sheafificationCompIso α).inv.app P ≫ (scalarExtension α).map e₁.inv) ⊗ₘ
              ((sheafificationCompIso α).inv.app Q ≫ (scalarExtension α).map e₂.inv)) := by
  let P := M.val
  let Q := N.val
  let e₁ := (moduleSheafificationValIso R M).symm
  let e₂ := (moduleSheafificationValIso R N).symm
  let S := moduleSheafification R
  let G := PresheafOfModules.SameSiteTensorExtension.functor α.hom ⋙ moduleSheafification R'
  let W := Tensor.weakEquivalences R
  letI : S.Monoidal := Tensor.sheafificationMonoidal R
  letI : G.Monoidal := compositeMonoidal α
  letI : Localization.Lifting S W G (scalarExtension α) := ⟨sheafificationCompIso α⟩
  let e := sheafificationCompIso α
  let d := (Functor.Monoidal.μIso S P Q).symm ≪≫ CategoryTheory.MonoidalCategory.tensorIso e₁.symm e₂.symm
  let k := CategoryTheory.MonoidalCategory.tensorIso
      ((scalarExtension α).mapIso e₁ ≪≫ e.app P)
      ((scalarExtension α).mapIso e₂ ≪≫ e.app Q) ≪≫
    Functor.Monoidal.μIso G P Q ≪≫ (e.app (P ⊗ Q)).symm ≪≫
      (scalarExtension α).mapIso d
  have hk : tensorIso α M N = k := by
    apply Iso.ext
    exact Localization.Monoidal.curriedTensorPreIsoPost_hom_app_app'
      S W (scalarExtension α) G e₁ e₂
  rw [hk]
  simp only [k, d, Iso.trans_inv, tensorIso_inv, Functor.mapIso_inv, Iso.symm_inv,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom, Functor.map_comp,
    Category.assoc]
  rfl


/-- The inverse descent comparison recovers the original scalar-extension unit. -/
theorem sheafificationCompIso_inv_unit_apply
    (P : PresheafOfModules.{w} (sourceRing (R := R)).obj)
    (U : Cᵒᵖ) (m : P.obj U) :
    ((sheafificationCompIso α).inv.app P).val.app U
      ((moduleSheafificationUnitToVal R'
        ((PresheafOfModules.SameSiteTensorExtension.functor α.hom).obj P)).app U
          ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U, (α.hom.app U).hom] m)) =
      ((adjunction (scalarMap α) (source_mul_comm (R := R))
        (target_mul_comm (R' := R'))).unit.app ((moduleSheafification R).obj P)).val.app U
          ((moduleSheafificationUnitToVal R P).app U m) := by
  let z := ((adjunction (scalarMap α) (source_mul_comm (R := R))
    (target_mul_comm (R' := R'))).unit.app ((moduleSheafification R).obj P)).val.app U
      ((moduleSheafificationUnitToVal R P).app U m)
  have h := congrArg (((sheafificationCompIso α).inv.app P).val.app U)
    (sheafificationCompIso_unit_apply α P U m)
  have he : ((sheafificationCompIso α).inv.app P).val.app U
      (((sheafificationCompIso α).hom.app P).val.app U z) = z :=
    congrArg (fun k => k.val.app U z) ((sheafificationCompIso α).hom_inv_id_app P)
  exact h.symm.trans he

set_option backward.isDefEq.respectTransparency false in
/-- The existing restriction comparison retains pure tensor sections. -/
private theorem restriction_tensorSection (F G : ringedSiteModuleCategory.{c, v, w, w} J R')
    (U : Cᵒᵖ) (x : F.val.obj U) (y : G.val.obj U) :
    (Restriction.tensorComparison α F G).val.app U (tensorSection R U x y) =
      tensorSection R' U x y := by
  let P := PresheafOfModules.Monoidal.tensorObj
    ((restrictionAlong α).obj F).val ((restrictionAlong α).obj G).val
  let Q := PresheafOfModules.Monoidal.tensorObj F.val G.val
  let f := PresheafOfModules.Restriction.tensorComparison α.hom F.val G.val
  have h := ((moduleSheafificationAdjunction R).homEquiv P
    ((restrictionAlong α).obj ((moduleSheafification R').obj Q))).apply_symm_apply
      (f ≫ (PresheafOfModules.restrictScalars (ringSheafMap α).hom).map
        ((moduleSheafificationUnit R').app Q))
  let t := (moduleSheafificationUnitToVal R P).app U (x ⊗ₜ[R.obj.obj U] y)
  have he : (ModuleSheafification.tensorObjIso R ((restrictionAlong α).obj F)
        ((restrictionAlong α).obj G)).hom.val.app U
      ((ModuleSheafification.tensorObjIso R ((restrictionAlong α).obj F)
        ((restrictionAlong α).obj G)).inv.val.app U t) = t :=
    congrArg (fun k => k.val.app U t)
    (ModuleSheafification.tensorObjIso R ((restrictionAlong α).obj F)
      ((restrictionAlong α).obj G)).inv_hom_id
  change (ModuleSheafification.tensorObjIso R' F G).inv.val.app U
    ((ModuleSheafification.mapToRestriction α f).val.app U
      ((ModuleSheafification.tensorObjIso R ((restrictionAlong α).obj F)
        ((restrictionAlong α).obj G)).hom.val.app U
          ((ModuleSheafification.tensorObjIso R ((restrictionAlong α).obj F)
            ((restrictionAlong α).obj G)).inv.val.app U t))) = _
  rw [he]
  have hh := congrArg (fun k => k.app U (x ⊗ₜ[R.obj.obj U] y)) h
  change (ModuleSheafification.mapToRestriction α f).val.app U t =
    (moduleSheafificationUnitToVal R' Q).app U (f.app U (x ⊗ₜ[R.obj.obj U] y)) at hh
  rw [hh]
  have ht : f.app U (x ⊗ₜ[R.obj.obj U] y) = x ⊗ₜ[R'.obj.obj U] y :=
    PresheafOfModules.Restriction.tensorComparisonApp_tmul α.hom F.val G.val U x y
  rw [ht]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified inverse tensor comparison sends the unit of a pure tensor to the pure tensor of the two units. -/
theorem tensorIso_inv_unit_tensorSection (M N : SheafOfModules.{w} (sourceRing (R := R)))
    (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (tensorIso α M N).inv.val.app U
      (((adjunction (scalarMap α) (source_mul_comm (R := R))
        (target_mul_comm (R' := R'))).unit.app (tensorObj M N)).val.app U
          (tensorSection R U m n)) =
      tensorSection R' U
        (((adjunction (scalarMap α) (source_mul_comm (R := R))
          (target_mul_comm (R' := R'))).unit.app M).val.app U m)
        (((adjunction (scalarMap α) (source_mul_comm (R := R))
          (target_mul_comm (R' := R'))).unit.app N).val.app U n) := by
  let F := scalarExtension α
  let a := adjunction (scalarMap α) (source_mul_comm (R := R))
    (target_mul_comm (R' := R'))
  let S := moduleSheafification R
  let T := moduleSheafification R'
  let E := PresheafOfModules.SameSiteTensorExtension.functor α.hom
  let G := E ⋙ T
  letI : G.Monoidal := compositeMonoidal α
  let P := M.val
  let Q := N.val
  let eM := moduleSheafificationValIso R M
  let eN := moduleSheafificationValIso R N
  let b : tensorObj M N ⟶ S.obj (P ⊗ Q) :=
    (eM.inv ⊗ₘ eN.inv) ≫ (Functor.Monoidal.μIso S P Q).hom
  let e := sheafificationCompIso α
  let cM := e.inv.app P ≫ F.map eM.hom
  let cN := e.inv.app Q ≫ F.map eN.hom
  letI := (α.hom.app U).hom.toAlgebra
  have hb : b.val.app U (tensorSection R U m n) =
      (moduleSheafificationUnitToVal R (P ⊗ Q)).app U (m ⊗ₜ[R.obj.obj U] n) := by
    change (Functor.Monoidal.μIso S P Q).hom.val.app U
      ((eM.inv ⊗ₘ eN.inv).val.app U (tensorSection R U m n)) = _
    rw [tensorSection_naturality, sheafificationValIso_inv_apply,
      sheafificationValIso_inv_apply]
    exact sheafification_tensorSection R P Q U m n
  have hstart : (F.map b ≫ e.hom.app (P ⊗ Q)).val.app U
      ((a.unit.app (tensorObj M N)).val.app U (tensorSection R U m n)) =
      (moduleSheafificationUnitToVal R' (E.obj (P ⊗ Q))).app U
        ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] (m ⊗ₜ[R.obj.obj U] n)) := by
    have h := congrArg (fun k => k.val.app U (tensorSection R U m n))
      (a.unit.naturality b)
    change (a.unit.app (S.obj (P ⊗ Q))).val.app U
        (b.val.app U (tensorSection R U m n)) =
      (F.map b).val.app U
        ((a.unit.app (tensorObj M N)).val.app U (tensorSection R U m n)) at h
    exact (congrArg ((e.hom.app (P ⊗ Q)).val.app U) h.symm).trans
      ((congrArg (fun z => (e.hom.app (P ⊗ Q)).val.app U
          ((a.unit.app (S.obj (P ⊗ Q))).val.app U z)) hb).trans
        (sheafificationCompIso_unit_apply α (P ⊗ Q) U (m ⊗ₜ[R.obj.obj U] n)))
  have hmiddle : (Functor.Monoidal.μIso G P Q).inv.val.app U
      ((moduleSheafificationUnitToVal R' (E.obj (P ⊗ Q))).app U
        ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] (m ⊗ₜ[R.obj.obj U] n))) =
      tensorSection R' U
        ((moduleSheafificationUnitToVal R' (E.obj P)).app U
          ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] m))
        ((moduleSheafificationUnitToVal R' (E.obj Q)).app U
          ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] n)) := by
    let d := PresheafOfModules.SameSiteTensorExtension.tensorInv α.hom P Q
    have h := congrArg (fun k => k.app U
      ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] (m ⊗ₜ[R.obj.obj U] n)))
        ((ModuleSheafification.sheafificationForgetAdjunction R').unit.naturality d)
    change (moduleSheafificationUnitToVal R' (E.obj P ⊗ E.obj Q)).app U
        (d.app U ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] (m ⊗ₜ[R.obj.obj U] n))) =
      (T.map d).val.app U
        ((moduleSheafificationUnitToVal R' (E.obj (P ⊗ Q))).app U
          ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] (m ⊗ₜ[R.obj.obj U] n))) at h
    change (Functor.Monoidal.μIso T (E.obj P) (E.obj Q)).inv.val.app U
      ((T.map d).val.app U _) = _
    rw [← h]
    dsimp only [d]
    rw [PresheafOfModules.SameSiteTensorExtension.tensorInv_one_tmul]
    exact sheafification_tensorSection_inv R' (E.obj P) (E.obj Q) U
      ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] m)
      ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] n)
  have hfactor (K : SheafOfModules.{w} (sourceRing (R := R))) (k : K.val.obj U) :
      (e.inv.app K.val ≫ F.map (moduleSheafificationValIso R K).hom).val.app U
        ((moduleSheafificationUnitToVal R' (E.obj K.val)).app U
          ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U] k)) =
        (a.unit.app K).val.app U k := by
    have hq := sheafificationCompIso_inv_unit_apply α K.val U k
    have hmap := congrArg ((F.map (moduleSheafificationValIso R K).hom).val.app U) hq
    have h := congrArg (fun z => z.val.app U
      ((moduleSheafificationUnitToVal R K.val).app U k))
        (a.unit.naturality (moduleSheafificationValIso R K).hom)
    change (a.unit.app K).val.app U
        ((moduleSheafificationValIso R K).hom.val.app U
          ((moduleSheafificationUnitToVal R K.val).app U k)) =
      (F.map (moduleSheafificationValIso R K).hom).val.app U
        ((a.unit.app ((moduleSheafification R).obj K.val)).val.app U
          ((moduleSheafificationUnitToVal R K.val).app U k)) at h
    have he : (moduleSheafificationValIso R K).hom.val.app U
        ((moduleSheafificationUnitToVal R K.val).app U k) = k :=
      (congrArg ((moduleSheafificationValIso R K).hom.val.app U)
        (sheafificationValIso_inv_apply R K U k)).symm.trans
          (congrArg (fun z => z.val.app U k) (moduleSheafificationValIso R K).inv_hom_id)
    exact hmap.trans (h.symm.trans (congrArg ((a.unit.app K).val.app U) he))
  rw [tensorIso_inv_presentation α M N]
  change (cM ⊗ₘ cN).val.app U
    ((Functor.Monoidal.μIso G P Q).inv.val.app U
      ((F.map b ≫ e.hom.app (P ⊗ Q)).val.app U
        ((a.unit.app (tensorObj M N)).val.app U (tensorSection R U m n)))) = _
  rw [hstart, hmiddle, tensorSection_naturality, hfactor M m, hfactor N n]

/-- The inverse of the actual scalar-extension tensor comparison is the mate of the two adjunction units followed by the canonical restriction tensor comparison. -/
theorem tensorIso_inv_mate (M N : SheafOfModules.{w} (sourceRing (R := R))) :
    (adjunction (scalarMap α) (source_mul_comm (R := R))
      (target_mul_comm (R' := R'))).homEquiv _ _ (tensorIso α M N).inv =
      ((adjunction (scalarMap α) (source_mul_comm (R := R))
        (target_mul_comm (R' := R'))).unit.app M ⊗ₘ
       (adjunction (scalarMap α) (source_mul_comm (R := R))
        (target_mul_comm (R' := R'))).unit.app N) ≫
          SheafOfModules.RingedSite.Restriction.tensorComparison α
            ((scalarExtension α).obj M) ((scalarExtension α).obj N) := by
  rw [Adjunction.homEquiv_unit]
  apply SheafOfModules.RingedSite.BilinearMap.tensorHom_ext
  intro U m n
  let a := adjunction (scalarMap α) (source_mul_comm (R := R))
    (target_mul_comm (R' := R'))
  let F := scalarExtension α
  have hunit := tensorIso_inv_unit_tensorSection α M N U m n
  have hnat := tensorSection_naturality R (a.unit.app M) (a.unit.app N) U m n
  have hres := restriction_tensorSection α (F.obj M) (F.obj N) U
    ((a.unit.app M).val.app U m) ((a.unit.app N).val.app U n)
  exact hunit.trans ((congrArg ((Restriction.tensorComparison α (F.obj M)
    (F.obj N)).val.app U) hnat).trans hres).symm


/-- The mixed comparison on module sheaves, using the existing tensor-and-sheafification
tensor isomorphism and the actual scalar-extension counit. These are the termwise maps
needed for a K-flat model of the derived mixed comparison. -/
def mixedProjectionFormulaHom
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R'))) :
    tensorObj P ((SheafOfModules.restrictScalars (scalarMap α)).obj M) ⟶
      (SheafOfModules.restrictScalars (scalarMap α)).obj
        (tensorObj ((scalarExtension α).obj P) M) :=
  (adjunction (scalarMap α) (source_mul_comm (R := R))
    (target_mul_comm (R' := R'))).projectionFormulaMateOf
      (fun A B => (tensorIso α A B).inv) P M

/-- Transposing the termwise mixed comparison recovers precisely the existing tensorator
followed by the scalar-extension counit. -/
theorem mixedProjectionFormulaHom_spec
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R'))) :
    ((adjunction (scalarMap α) (source_mul_comm (R := R))
      (target_mul_comm (R' := R'))).homEquiv _ _).symm
        (mixedProjectionFormulaHom α P M) =
      (tensorIso α P ((SheafOfModules.restrictScalars (scalarMap α)).obj M)).inv ≫
        (𝟙 ((scalarExtension α).obj P) ⊗ₘ
          (adjunction (scalarMap α) (source_mul_comm (R := R))
            (target_mul_comm (R' := R'))).counit.app M) := by
  exact (adjunction (scalarMap α) (source_mul_comm (R := R))
    (target_mul_comm (R' := R'))).projectionFormulaMateOf_spec _ P M

set_option backward.isDefEq.respectTransparency false in
/-- The termwise mixed comparison sends p ⊗ m to (1 ⊗ p) ⊗ m, with the scalar
unit interpreted through the specified sheafification model. -/
theorem mixedProjectionFormulaHom_tensorSection
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R')))
    (U : Cᵒᵖ) (p : P.val.obj U) (m : M.val.obj U) :
    (mixedProjectionFormulaHom α P M).val.app U (tensorSection R U p m) =
      tensorSection R' U
        (((adjunction (scalarMap α) (source_mul_comm (R := R))
          (target_mul_comm (R' := R'))).unit.app P).val.app U p) m := by
  let a := adjunction (scalarMap α) (source_mul_comm (R := R))
    (target_mul_comm (R' := R'))
  let N := (SheafOfModules.restrictScalars (scalarMap α)).obj M
  have ht : (a.counit.app M).val.app U ((a.unit.app N).val.app U m) = m := by
    exact congrArg (fun f => f.val.app U m) (a.right_triangle_components M)
  change (a.homEquiv _ _ ((tensorIso α P N).inv ≫
    (𝟙 ((scalarExtension α).obj P) ⊗ₘ a.counit.app M))).val.app U
      (tensorSection R U p m) = _
  rw [Adjunction.homEquiv_unit]
  change (𝟙 ((scalarExtension α).obj P) ⊗ₘ a.counit.app M).val.app U
    ((tensorIso α P N).inv.val.app U
      ((a.unit.app (tensorObj P N)).val.app U (tensorSection R U p m))) = _
  rw [tensorIso_inv_unit_tensorSection α P N U p m,
    tensorSection_naturality]
  change tensorSection R' U ((a.unit.app P).val.app U p)
    ((a.counit.app M).val.app U ((a.unit.app N).val.app U m)) = _
  rw [ht]

/-- The unit comparison comes from the actual scalar-extension unit maps. -/
def unitIso : 𝟙_ (SheafOfModules.{w} (targetRing (R' := R'))) ≅
    (scalarExtension α).obj (𝟙_ (SheafOfModules.{w} (sourceRing (R := R)))) :=
  (coreMonoidal α).εIso


section MixedInverse

set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise mixed inverse, using the two tensor symmetries and the explicit
base-change cancellation (itself constructed by tensor lifts). -/
def mixedInverseApp
    (P : PresheafOfModules.{w} (sourceRing (R := R)).obj)
    (M : PresheafOfModules.{w} (targetRing (R' := R')).obj) (U : Cᵒᵖ) :
    ((PresheafOfModules.restrictScalars (scalarMap α).hom).obj
      ((PresheafOfModules.SameSiteTensorExtension.functor α.hom).obj P ⊗ M)).obj U ⟶
    (P ⊗ (PresheafOfModules.restrictScalars (scalarMap α).hom).obj M).obj U := by
  let A := R.obj.obj U
  let B := R'.obj.obj U
  letI := (α.hom.app U).hom.toAlgebra
  let N := ((ModuleCat.restrictScalars (α.hom.app U).hom).obj (M.obj U))
  letI : IsScalarTower A B N := ⟨fun r s m => by
    change ((α.hom.app U).hom r * s) • (show M.obj U from m) = _
    exact mul_smul _ _ _⟩
  change (ModuleCat.restrictScalars (α.hom.app U).hom).obj
      (ModuleCat.of B ((B ⊗[A] P.obj U) ⊗[B] M.obj U)) ⟶
    ModuleCat.of A (P.obj U ⊗[A] N)
  exact ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (α.hom.app U).hom).obj
      (ModuleCat.of B ((B ⊗[A] P.obj U) ⊗[B] M.obj U)))
    (Y := ModuleCat.of A (P.obj U ⊗[A] N))
    ((TensorProduct.comm A N (P.obj U)).toLinearMap.comp
      (((TensorProduct.AlgebraTensorModule.cancelBaseChange A B B N (P.obj U)).toLinearMap.restrictScalars A).comp
        ((TensorProduct.comm B (B ⊗[A] P.obj U) N).toLinearMap.restrictScalars A)))

set_option backward.isDefEq.respectTransparency false in
/-- The explicit cancellation sends an extended tensor generator to scalar multiplication
in the second factor. -/
theorem mixedInverseApp_tmul
    (P : PresheafOfModules.{w} (sourceRing (R := R)).obj)
    (M : PresheafOfModules.{w} (targetRing (R' := R')).obj)
    (U : Cᵒᵖ) (a : R'.obj.obj U) (p : P.obj U) (m : M.obj U) :
    letI := (α.hom.app U).hom.toAlgebra
    (mixedInverseApp α P M U).hom
      ((a ⊗ₜ[R.obj.obj U] p) ⊗ₜ[R'.obj.obj U] m) =
      (show (P ⊗ (PresheafOfModules.restrictScalars (scalarMap α).hom).obj M).obj U
        from p ⊗ₜ[R.obj.obj U] (a • m)) := by
  rfl

/-- Compatibility of the explicit sectionwise cancellation with restriction. -/
theorem mixedInverseApp_naturality
    (P : PresheafOfModules.{w} (sourceRing (R := R)).obj)
    (M : PresheafOfModules.{w} (targetRing (R' := R')).obj)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    let Q := (PresheafOfModules.restrictScalars (scalarMap α).hom).obj
      ((PresheafOfModules.SameSiteTensorExtension.functor α.hom).obj P ⊗ M)
    let T := P ⊗ (PresheafOfModules.restrictScalars (scalarMap α).hom).obj M
    Q.map i ≫ (ModuleCat.restrictScalars ((sourceRing (R := R)).obj.map i).hom).map
        (mixedInverseApp α P M V) = mixedInverseApp α P M U ≫ T.map i := by
  sorry

/-- The presheaf mixed inverse has the specified cancellation on every object. -/
def mixedInversePresheaf
    (P : PresheafOfModules.{w} (sourceRing (R := R)).obj)
    (M : PresheafOfModules.{w} (targetRing (R' := R')).obj) :
    (PresheafOfModules.restrictScalars (scalarMap α).hom).obj
        ((PresheafOfModules.SameSiteTensorExtension.functor α.hom).obj P ⊗ M) ⟶
      P ⊗ (PresheafOfModules.restrictScalars (scalarMap α).hom).obj M where
  app := mixedInverseApp α P M
  naturality := mixedInverseApp_naturality α P M

set_option backward.isDefEq.respectTransparency false in
/-- Descent of the explicit mixed cancellation through monoidal sheafification.
The inverse restriction/sheafification comparison is the existing pointwise identity. -/
def mixedProjectionFormulaInv
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R'))) :
    (SheafOfModules.restrictScalars (scalarMap α)).obj
        (tensorObj ((scalarExtension α).obj P) M) ⟶
      tensorObj P ((SheafOfModules.restrictScalars (scalarMap α)).obj M) := by
  let E := (PresheafOfModules.SameSiteTensorExtension.functor α.hom).obj P.val
  let S := moduleSheafification R'
  let G := SheafOfModules.restrictScalars (scalarMap α)
  exact G.map ((𝟙 (S.obj E) ⊗ₘ (moduleSheafificationValIso R' M).inv) ≫
      (Functor.Monoidal.μIso S E M.val).hom) ≫
    (ModuleSheafification.restrictionComponentIso α (E ⊗ M.val)).inv ≫
    (moduleSheafification R).map (mixedInversePresheaf α P.val M.val) ≫
    (ModuleSheafification.tensorObjIso R P (G.obj M)).inv

/-- The descended inverse on local scalar-extension generators. -/
theorem mixedProjectionFormulaInv_tensorSection
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R')))
    (U : Cᵒᵖ) (a : R'.obj.obj U) (p : P.val.obj U) (m : M.val.obj U) :
    (mixedProjectionFormulaInv α P M).val.app U
      (tensorSection R' U
        (scalarTensorSection (scalarMap α) (source_mul_comm (R := R))
          (target_mul_comm (R' := R')) P U a p) m) =
      tensorSection R U p (a • m) := by
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- First inverse law for the two specified mixed maps. -/
theorem mixedProjectionFormula_hom_inv_id
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R'))) :
    mixedProjectionFormulaHom α P M ≫ mixedProjectionFormulaInv α P M = 𝟙 _ := by
  apply BilinearMap.tensorHom_ext
  intro U p m
  change (mixedProjectionFormulaInv α P M).val.app U
    ((mixedProjectionFormulaHom α P M).val.app U (tensorSection R U p m)) = _
  rw [mixedProjectionFormulaHom_tensorSection]
  change (mixedProjectionFormulaInv α P M).val.app U
    (tensorSection R' U
      (scalarTensorSection (scalarMap α) (source_mul_comm (R := R))
        (target_mul_comm (R' := R')) P U 1 p) m) = _
  rw [mixedProjectionFormulaInv_tensorSection, one_smul]
  rfl

/-- Second inverse law for the two specified mixed maps. -/
theorem mixedProjectionFormula_inv_hom_id
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R'))) :
    mixedProjectionFormulaInv α P M ≫ mixedProjectionFormulaHom α P M = 𝟙 _ := by
  sorry

/-- The mixed projection isomorphism with both maps constructed before the inverse laws. -/
def mixedProjectionFormulaIso
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R'))) :
    tensorObj P ((SheafOfModules.restrictScalars (scalarMap α)).obj M) ≅
      (SheafOfModules.restrictScalars (scalarMap α)).obj
        (tensorObj ((scalarExtension α).obj P) M) where
  hom := mixedProjectionFormulaHom α P M
  inv := mixedProjectionFormulaInv α P M
  hom_inv_id := mixedProjectionFormula_hom_inv_id α P M
  inv_hom_id := mixedProjectionFormula_inv_hom_id α P M

/-- The packaged forward map is the original specified mate. -/
@[simp] theorem mixedProjectionFormulaIso_hom
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R'))) :
    (mixedProjectionFormulaIso α P M).hom = mixedProjectionFormulaHom α P M := rfl

/-- The packaged inverse is the descended explicit cancellation. -/
@[simp] theorem mixedProjectionFormulaIso_inv
    (P : SheafOfModules.{w} (sourceRing (R := R)))
    (M : SheafOfModules.{w} (targetRing (R' := R'))) :
    (mixedProjectionFormulaIso α P M).inv = mixedProjectionFormulaInv α P M := rfl

/-- Naturality of the forward mixed comparison in both module arguments. -/
theorem mixedProjectionFormulaHom_naturality
    {P Q : SheafOfModules.{w} (sourceRing (R := R))}
    {M N : SheafOfModules.{w} (targetRing (R' := R'))} (f : P ⟶ Q) (g : M ⟶ N) :
    (f ⊗ₘ (SheafOfModules.restrictScalars (scalarMap α)).map g) ≫
        mixedProjectionFormulaHom α Q N =
      mixedProjectionFormulaHom α P M ≫
        (SheafOfModules.restrictScalars (scalarMap α)).map
          ((scalarExtension α).map f ⊗ₘ g) := by
  apply BilinearMap.tensorHom_ext
  intro U p m
  change (mixedProjectionFormulaHom α Q N).val.app U
      ((f ⊗ₘ (SheafOfModules.restrictScalars (scalarMap α)).map g).val.app U
        (tensorSection R U p m)) =
    ((SheafOfModules.restrictScalars (scalarMap α)).map
      ((scalarExtension α).map f ⊗ₘ g)).val.app U
        ((mixedProjectionFormulaHom α P M).val.app U (tensorSection R U p m))
  rw [tensorSection_naturality, mixedProjectionFormulaHom_tensorSection,
    mixedProjectionFormulaHom_tensorSection]
  change _ = (((scalarExtension α).map f ⊗ₘ g).val.app U)
    (tensorSection R' U _ m)
  rw [tensorSection_naturality]
  exact congrArg (fun x => tensorSection R' U x (g.val.app U m))
    (congrArg (fun k => k.val.app U p)
      ((adjunction (scalarMap α) (source_mul_comm (R := R))
        (target_mul_comm (R' := R'))).unit.naturality f))

/-- Naturality of the explicit reverse comparison in both module arguments. -/
theorem mixedProjectionFormulaInv_naturality
    {P Q : SheafOfModules.{w} (sourceRing (R := R))}
    {M N : SheafOfModules.{w} (targetRing (R' := R'))} (f : P ⟶ Q) (g : M ⟶ N) :
    (SheafOfModules.restrictScalars (scalarMap α)).map
        ((scalarExtension α).map f ⊗ₘ g) ≫ mixedProjectionFormulaInv α Q N =
      mixedProjectionFormulaInv α P M ≫
        (f ⊗ₘ (SheafOfModules.restrictScalars (scalarMap α)).map g) := by
  apply (cancel_mono (mixedProjectionFormulaIso α Q N).hom).mp
  simp only [Category.assoc, mixedProjectionFormulaIso,
    mixedProjectionFormula_inv_hom_id, Category.comp_id]
  rw [mixedProjectionFormulaHom_naturality α f g]
  simp only [← Category.assoc, mixedProjectionFormula_inv_hom_id, Category.id_comp]

end MixedInverse

end SheafOfModules.TensorScalarExtension.Commutative
