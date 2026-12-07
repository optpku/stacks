module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.IdealMultiple
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.FlatMorphismSquare

/-!
# Canonical comparison maps for a strict first-order thickening square

For a commutative square of first-order thickenings of ring sheaves, the comparison
`f^* J ⊗_O F ⟶ I ⊗_O F ⟶ I F'` is the tensor of `kernelPullbackMap` followed by
`infMap` of the mixed-scalar extension `ofPullback π F'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.ChangeOfRings
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O' O : Sheaf J CommRingCat.{max u v}} (π : O' ⟶ O)
variable [(restrictScalars (ringSheafMap π)).IsRightAdjoint]

/-- Square-zero annihilation of the kernel of the scalar-extension unit. -/
theorem idealMulO'_isAnnihilated [IsFirstOrderThickening π]
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    IdealSheaf.IsAnnihilated (KernelIdeal.subobject π) (idealMulO' π F') := sorry

/-- Descend the annihilated kernel to the quotient ring sheaf, then transport its
scalars using the explicit local quotient inverse. -/
def idealMulDescended [IsFirstOrderThickening π]
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    ringedSiteModuleCategory.{u, v, max u v, max u v} J O :=
  (restrictScalars (ringSheafMap (KernelIdeal.quotientComparisonInv π))).obj
    (IdealSheaf.Quotient.descend (KernelIdeal.subobject π) (idealMulO' π F')
      (idealMulO'_isAnnihilated π F'))

/-- The additive comparison supplied by quotient-module sheafification. -/
def idealMulDescendedForgetIso [IsFirstOrderThickening π]
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    (SheafOfModules.toSheaf (ringSheaf J O')).obj
        ((restrictionAlong π).obj (idealMulDescended π F')) ≅
      (SheafOfModules.toSheaf (ringSheaf J O')).obj (idealMulO' π F') :=
  IdealSheaf.Quotient.forgetIso (KernelIdeal.subobject π) (idealMulO' π F')
    (idealMulO'_isAnnihilated π F')

set_option backward.isDefEq.respectTransparency false in
/-- Pulling the descended action back along π recovers the original action.
This follows from the quotient-action projection formula and the factorization of π
through its quotient by the kernel. -/
theorem idealMulDescendedForgetIso_smul [IsFirstOrderThickening π]
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O')
    (U : Cᵒᵖ) (r : (ringSheaf J O').obj.obj U)
    (m : ((restrictionAlong π).obj (idealMulDescended π F')).val.obj U) :
    (idealMulDescendedForgetIso π F').hom.hom.app U (r • m) =
      ((idealMulO' π F').val.obj U).isModule.smul r
        ((idealMulDescendedForgetIso π F').hom.hom.app U m) := by
  let I := KernelIdeal.subobject π
  let K := idealMulO' π F'
  let h := idealMulO'_isAnnihilated π F'
  let e := IdealSheaf.Quotient.forgetIso I K h
  have hfac : π ≫ KernelIdeal.quotientComparisonInv π =
      IdealSheaf.Quotient.projection I := by
    calc
      π ≫ KernelIdeal.quotientComparisonInv π =
          (IdealSheaf.Quotient.projection I ≫ KernelIdeal.quotientComparison π) ≫
            KernelIdeal.quotientComparisonInv π :=
        congrArg (fun f ↦ f ≫ KernelIdeal.quotientComparisonInv π)
          (KernelIdeal.projection_comp_quotientComparison π).symm
      _ = _ := by
        have hqi : KernelIdeal.quotientComparison π ≫
            KernelIdeal.quotientComparisonInv π = 𝟙 _ :=
          (KernelIdeal.quotientComparisonIso π).hom_inv_id
        rw [Category.assoc, hqi, Category.comp_id]
  have hfacU : (KernelIdeal.quotientComparisonInv π).hom.app U (π.hom.app U r) =
      (CategoryTheory.toSheafify J (IdealSheaf.Quotient.presheaf I)).app U
        (IdealSheaf.Quotient.sectionProjection I U r) :=
    congrArg (fun f ↦ f.hom.app U r) hfac
  have hi (x : (IdealSheaf.Quotient.descend I K h).val.obj U) :
      e.inv.hom.app U (e.hom.hom.app U x) = x :=
    congrArg (fun f ↦ f.hom.app U x) e.hom_inv_id
  have hm : IdealSheaf.Quotient.unitApp I K h U (e.hom.hom.app U m) = m := by
    have hc := congrArg (e.inv.hom.app U)
      (IdealSheaf.Quotient.forgetIso_unit I K h U (e.hom.hom.app U m))
    change e.inv.hom.app U (e.hom.hom.app U
        (IdealSheaf.Quotient.unitApp I K h U (e.hom.hom.app U m))) =
      e.inv.hom.app U (e.hom.hom.app U m) at hc
    simp only [hi] at hc
    exact hc
  change e.hom.hom.app U
    (((IdealSheaf.Quotient.descend I K h).val.obj U).isModule.smul
      ((KernelIdeal.quotientComparisonInv π).hom.app U (π.hom.app U r)) m) = _
  rw [hfacU]
  have hs := IdealSheaf.Quotient.smul_projection I K h U r (e.hom.hom.app U m)
  rw [hm] at hs
  exact hs

/-- The descended kernel has the original kernel as its restriction of scalars.
Both maps are the actual additive sheafification comparisons. -/
def idealMulDescendedIso [IsFirstOrderThickening π]
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    (restrictionAlong π).obj (idealMulDescended π F') ≅ idealMulO' π F' where
  hom := ⟨PresheafOfModules.homMk (idealMulDescendedForgetIso π F').hom.hom
    (idealMulDescendedForgetIso_smul π F')⟩
  inv := ⟨PresheafOfModules.homMk (idealMulDescendedForgetIso π F').inv.hom (by
    intro U r m
    have hi (x : ((restrictionAlong π).obj (idealMulDescended π F')).val.obj U) :
        (idealMulDescendedForgetIso π F').inv.hom.app U
          ((idealMulDescendedForgetIso π F').hom.hom.app U x) = x :=
      congrArg (fun f ↦ f.hom.app U x) (idealMulDescendedForgetIso π F').hom_inv_id
    have hs := congrArg ((idealMulDescendedForgetIso π F').inv.hom.app U)
      (idealMulDescendedForgetIso_smul π F' U r
        ((idealMulDescendedForgetIso π F').inv.hom.app U m))
    have hj (x : (idealMulO' π F').val.obj U) :
        (idealMulDescendedForgetIso π F').hom.hom.app U
          ((idealMulDescendedForgetIso π F').inv.hom.app U x) = x :=
      congrArg (fun f ↦ f.hom.app U x) (idealMulDescendedForgetIso π F').inv_hom_id
    rw [hi, hj] at hs
    exact hs.symm)⟩
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    ext U m
    exact congrArg (fun f ↦ f.hom.app U m) (idealMulDescendedForgetIso π F').hom_inv_id
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    ext U m
    exact congrArg (fun f ↦ f.hom.app U m) (idealMulDescendedForgetIso π F').inv_hom_id

/-- Along a first-order thickening, the extension-restriction unit is invertible on
`idealMulO' π F'`, since this kernel has an explicit descended module model. -/
instance instIsIso_extendRestrictUnit_idealMulO' [IsFirstOrderThickening π]
    {F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O'} :
    IsIso (extendRestrictUnit π (idealMulO' π F')) := by
  let ff := restrictScalarsFullyFaithfulOfIsLocallySurjective (ringSheafMap π)
  letI := ff.full
  letI := ff.faithful
  exact (extendRestrictAdjunction (ringSheafMap π)).isIso_unit_app_of_iso
    (idealMulDescendedIso π F').symm

/-- The inverse unit is obtained by extending the comparison into the descended
kernel, applying the adjunction counit, and returning to the original kernel. -/
def idealMulUnitInv [IsFirstOrderThickening π]
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    (restrictionAlong π).obj (idealMul π F') ⟶ idealMulO' π F' :=
  (restrictionAlong π).map
    (((extendRestrictAdjunction (ringSheafMap π)).homEquiv
      (idealMulO' π F') (idealMulDescended π F')).symm
        (idealMulDescendedIso π F').inv) ≫
    (idealMulDescendedIso π F').hom

set_option backward.isDefEq.respectTransparency false in
/-- The unit followed by its explicit inverse is the identity (the triangle identity). -/
@[simp] theorem extendRestrictUnit_idealMulUnitInv [IsFirstOrderThickening π]
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    extendRestrictUnit π (idealMulO' π F') ≫ idealMulUnitInv π F' = 𝟙 _ := by
  dsimp only [idealMulUnitInv]
  change ((extendRestrictAdjunction (ringSheafMap π)).homEquiv _ _
    (((extendRestrictAdjunction (ringSheafMap π)).homEquiv _ _).symm
      (idealMulDescendedIso π F').inv)) ≫ (idealMulDescendedIso π F').hom = _
  rw [Equiv.apply_symm_apply, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse followed by the unit is the identity. -/
@[simp] theorem idealMulUnitInv_extendRestrictUnit [IsFirstOrderThickening π]
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    idealMulUnitInv π F' ≫ extendRestrictUnit π (idealMulO' π F') = 𝟙 _ := by
  apply (cancel_epi (extendRestrictUnit π (idealMulO' π F'))).1
  change (extendRestrictUnit π (idealMulO' π F') ≫ idealMulUnitInv π F') ≫
    extendRestrictUnit π (idealMulO' π F') =
      extendRestrictUnit π (idealMulO' π F') ≫ 𝟙 _
  rw [extendRestrictUnit_idealMulUnitInv, Category.id_comp, Category.comp_id]

/-- The mixed-scalar extension `0 ⟶ I F' ⟶ F' ⟶ i^* F' ⟶ 0` associated to an `O'`-module
`F'` on the first-order thickening `π`. -/
def ofPullback [IsFirstOrderThickening π] (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    Extension π where
  kernel := idealMul π F'
  middle := F'
  quot := (extendScalars (ringSheafMap π)).obj F'
  ι := idealMulUnitInv π F' ≫
    kernel.ι (extendRestrictUnit π F')
  p := extendRestrictUnit π F'
  zero := by
    dsimp only [idealMul, idealMulO']
    rw [Category.assoc, kernel.condition, comp_zero]
    rfl
  shortExact := sorry

variable [hπ : IsFirstOrderThickening π]

/-- The kernel of `ofPullback π F'` is the `O`-module `I F'`. -/
theorem ofPullback_kernel
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    (ofPullback π F').kernel = idealMul π F' := rfl

/-- The middle term of `ofPullback π F'` is `F'`. -/
theorem ofPullback_middle
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    (ofPullback π F').middle = F' := rfl

/-- The quotient of `ofPullback π F'` is `i^* F'`. -/
theorem ofPullback_quot
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    (ofPullback π F').quot = (extendScalars (ringSheafMap π)).obj F' := rfl

/-- The comparison `I ⊗_O F ⟶ I F'` obtained as `infMap` of `ofPullback π F'`. -/
def idealMulInfMap (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    moduleTensor (ideal π) ((extendScalars (ringSheafMap π)).obj F') ⟶
      idealMul π F' :=
  infMap hπ.isSquareZero (ofPullback π F')

/-- `idealMulInfMap` is `infMap` of `ofPullback π F'`. -/
theorem idealMulInfMap_eq
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    idealMulInfMap π F' = infMap hπ.isSquareZero (ofPullback π F') := rfl

variable {OB' OB : Sheaf J CommRingCat.{max u v}} {τ : OB' ⟶ OB}
variable [IsFirstOrderThickening τ]
variable (f : OB ⟶ O) [(restrictScalars (ringSheafMap f)).IsRightAdjoint]
variable (f' : OB' ⟶ O') (hcomm : f' ≫ π = τ ≫ f)

/-- The comparison `f^* J ⊗_O F ⟶ I ⊗_O F` induced by `kernelPullbackMap`. -/
def sourceIdealTensorMap
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    moduleTensor ((extendScalars (ringSheafMap f)).obj (ideal τ))
        ((extendScalars (ringSheafMap π)).obj F') ⟶
      moduleTensor (ideal π) ((extendScalars (ringSheafMap π)).obj F') :=
  moduleTensorMap (kernelPullbackMap f f' hcomm) (𝟙 _)

/-- `sourceIdealTensorMap` is the tensor morphism of `kernelPullbackMap` with `𝟙 F`. -/
theorem sourceIdealTensorMap_eq
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    sourceIdealTensorMap π f f' hcomm F' =
      moduleTensorMap (kernelPullbackMap f f' hcomm) (𝟙 _) := rfl

/-- The canonical comparison from the pulled-back base ideal tensored with the reduced
module to the ideal multiple of the original module. -/
def canonicalMap (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    moduleTensor ((extendScalars (ringSheafMap f)).obj (ideal τ))
        ((extendScalars (ringSheafMap π)).obj F') ⟶
      idealMul π F' :=
  sourceIdealTensorMap π f f' hcomm F' ≫ idealMulInfMap π F'

/-- `canonicalMap` is the composite `sourceIdealTensorMap ≫ idealMulInfMap`. -/
theorem canonicalMap_eq
    (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O') :
    canonicalMap π f f' hcomm F' =
      sourceIdealTensorMap π f f' hcomm F' ≫ idealMulInfMap π F' := rfl

end SheafOfModules.RingedSite.FirstOrderThickening
