module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Extension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ScalarDescent
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening

/-!
# The module `ℐℱ'` along a morphism of ringed spaces

The `𝒪_{X'}`-module `ℐℱ'` is the kernel of the pullback-pushforward unit
`ℱ' ⟶ i_* i^* ℱ'`. Along a first-order thickening this kernel carries a unique
`𝒪_X`-module structure, recovered by inverse image, and the canonical sequence
`0 ⟶ ℐℱ' ⟶ ℱ' ⟶ i_* i^* ℱ'` is a mixed-scalar extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.IdealSheaf
open scoped AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X X' : RingedSpace.{u}} (i : X ⟶ X')

/-- The `𝒪_{X'}`-module `ℐℱ'`, as the kernel of the pullback-pushforward unit of `ℱ'`. -/
def idealMul (F' : X'.Modules) : X'.Modules :=
  kernel ((pullbackPushforwardAdjunction i).unit.app F')

/-- `idealMul i F'` is the kernel of `ℱ' ⟶ i_* i^* ℱ'`. -/
theorem idealMul_eq (F' : X'.Modules) :
    idealMul i F' = kernel ((pullbackPushforwardAdjunction i).unit.app F') := rfl

/-- The inverse image of the reduction kernel as an `𝒪_X`-module. -/
def idealMulRestrict (F' : X'.Modules) : X.Modules :=
  (i^*).obj (idealMul i F')

/-- `idealMulRestrict i F'` is `i^*` of `idealMul i F'`. -/
theorem idealMulRestrict_eq (F' : X'.Modules) :
    idealMulRestrict i F' = (i^*).obj (idealMul i F') := rfl

/-- The canonical inclusion `ℐℱ' ⟶ ℱ'` of `𝒪_{X'}`-modules. -/
def idealMulι (F' : X'.Modules) : idealMul i F' ⟶ F' :=
  kernel.ι ((pullbackPushforwardAdjunction i).unit.app F')

/-- The inclusion of `ℐℱ'` composes to zero with the pullback-pushforward unit of `ℱ'`. -/
theorem idealMul_comp_unit (F' : X'.Modules) :
    idealMulι i F' ≫ (pullbackPushforwardAdjunction i).unit.app F' = 0 :=
  kernel.condition _

private theorem idealMul_tensor_hom_ext {X : RingedSpace.{u}}
    {F G H : X.Modules} {f g : F ⊗ G ⟶ H}
    (h : ∀ U (x : F.val.obj U) (y : G.val.obj U),
      f.val.app U (tensorSection X.sheaf U x y) =
      g.val.app U (tensorSection X.sheaf U x y)) : f = g := by
  let P := PresheafOfModules.Monoidal.tensorObj F.val G.val
  let e := ModuleSheafification.tensorObjIso X.sheaf F G
  apply (cancel_epi e.inv).mp
  apply (moduleSheafificationHomEquiv X.sheaf P H).injective
  rw (config := { transparency := .all }) [moduleSheafificationHomEquiv_apply X.sheaf P H (e.inv ≫ f),
    moduleSheafificationHomEquiv_apply X.sheaf P H (e.inv ≫ g)]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  exact h U x y

private theorem idealMul_unitAction_tensorSection {X : RingedSpace.{u}}
    (M : X.Modules) (U : (TopologicalSpace.Opens X)ᵒᵖ)
    (r : X.sheaf.obj.obj U) (m : M.val.obj U) :
    (((unitIsoTensorUnit (𝒪 := X.sheaf) ▷ᵢ M) ≪≫ λ_ M).hom.val.app U)
      (tensorSection X.sheaf U r m) = r • m := by
  let e := unitIsoTensorUnit (𝒪 := X.sheaf)
  change (λ_ M).hom.val.app U
    ((e.hom ▷ M).val.app U (tensorSection X.sheaf U r m)) = r • m
  have h := tensorSection_naturality X.sheaf e.hom (𝟙 M) U r m
  simp only [tensorHom_id, SheafOfModules.id_val, PresheafOfModules.id_app,
    ModuleCat.id_apply] at h
  rw (config := { transparency := .all }) [h, ← braiding_rightUnitor M]
  change (ρ_ M).hom.val.app U
    ((β_ (𝟙_ X.Modules) M).hom.val.app U
      (tensorSection X.sheaf U (e.hom.val.app U r) m)) = r • m
  rw (config := { transparency := .all }) [tensorSection_braiding X.sheaf U (e.hom.val.app U r) m,
    tensorSection_rightUnitor X.sheaf U m r]

/-- Vanishing of the categorical kernel-ideal action is equivalent to sectionwise
annihilation by the kernel of the structure-sheaf map. No thickening hypothesis is needed. -/
theorem kernelIdeal_action_eq_zero_iff {X X' : RingedSpace.{u}} (i : X ⟶ X')
    (M : X'.Modules) :
    action (kernelIdealSubobject i) M = 0 ↔
      SheafOfModules.IsAnnihilatedByKernel (toRingCatSheafHom i) M := by
  constructor
  · intro h U r m hr
    obtain ⟨s, hs⟩ := (KernelIdeal.mem_sectionIdeal_iff
      (commRingSheafPushforwardMap i) U r).mp hr
    have hval := congrArg (fun f => f.val.app U (tensorSection X'.sheaf U s m)) h
    rw (config := { transparency := .all }) [action_tensorSection (kernelIdealSubobject i) M U s m,
      idealMul_unitAction_tensorSection M U _ m] at hval
    change (KernelIdeal.ιApp (commRingSheafPushforwardMap i) U s) • m = 0 at hval
    simpa only [hs] using hval
  · intro h
    apply idealMul_tensor_hom_ext
    intro U s m
    rw (config := { transparency := .all }) [action_tensorSection (kernelIdealSubobject i) M U s m,
      idealMul_unitAction_tensorSection M U _ m]
    exact h U _ m (KernelIdeal.ιApp_mem_sectionIdeal (commRingSheafPushforwardMap i) U s)

private theorem idealMul_action_pushforward_zero {X X' : RingedSpace.{u}} (i : X ⟶ X')
    (F : X.Modules) : action (kernelIdealSubobject i) ((i _*).obj F) = 0 := by
  apply (kernelIdeal_action_eq_zero_iff i _).mpr
  intro U r m hr
  change (i.hom.c.app U r) •
    (show F.val.obj ((TopologicalSpace.Opens.map i.hom.base).op.obj U) from m) = 0
  rw (config := { transparency := .all }) [hr, zero_smul]

private theorem idealMul_action_tensorRight {X : RingedSpace.{u}}
    (I : Subobject (unitModule _ X.sheaf))
    (M N : X.Modules) :
    (α_ (I : X.Modules) M N).hom ≫ action I (M ⊗ N) =
      action I M ▷ N := by
  unfold action
  change (α_ (I : X.Modules) M N).hom ≫ (I.arrow ▷ (M ⊗ N)) ≫
      ((unitIsoTensorUnit (𝒪 := X.sheaf)).hom ▷ (M ⊗ N)) ≫ (λ_ (M ⊗ N)).hom =
    ((I.arrow ▷ M) ≫ ((unitIsoTensorUnit (𝒪 := X.sheaf)).hom ▷ M) ≫ (λ_ M).hom) ▷ N
  rw (config := { transparency := .all }) [← associator_naturality_left_assoc, ← associator_naturality_left_assoc,
    leftUnitor_tensor_hom]
  simp only [Iso.hom_inv_id_assoc, comp_whiskerRight]

/-- Along a first-order thickening, the pullback-pushforward unit of `ℱ'` is an epimorphism. -/
theorem instEpi_unit_app [IsFirstOrderThickening i] {F' : X'.Modules} :
    Epi ((pullbackPushforwardAdjunction i).unit.app F') := by
  let adj := pullbackPushforwardAdjunction i
  let η := adj.unit.app F'
  let N := image η
  let p : F' ⟶ N := factorThruImage η
  let j : N ⟶ (i _*).obj ((i ^*).obj F') := image.ι η
  letI : Mono j := inferInstanceAs (Mono (image.ι η))
  letI : Epi p := inferInstanceAs (Epi (factorThruImage η))
  -- The image is a submodule of a pushforward, so scalar descent applies to it.
  have hN : SheafOfModules.IsAnnihilatedByKernel (toRingCatSheafHom i) N := by
    intro U r m hr
    have hinj : Function.Injective (j.val.app U) := by
      exact (ModuleCat.mono_iff_injective
        ((SheafOfModules.evaluation X'.ringCatSheaf U).map j)).mp (by
          dsimp only [j]
          infer_instance)
    apply hinj
    rw (config := { transparency := .all }) [map_smul, map_zero]
    change (i.hom.c.app U r) •
      (show ((i ^*).obj F').val.obj ((TopologicalSpace.Opens.map i.hom.base).op.obj U)
        from j.val.app U m) = 0
    rw (config := { transparency := .all }) [hr, zero_smul]
  let t : (i _*).obj ((i ^*).obj F') ⟶ N :=
    (i _*).map ((i ^*).map p) ≫ ScalarDescent.unitInv i N hN
  have hpt : η ≫ t = p := by
    dsimp only [t, η]
    rw (config := { transparency := .all }) [← Category.assoc, adj.unit_naturality p, Category.assoc,
      ScalarDescent.unit_comp_unitInv i N hN, Category.comp_id]
  let ff := thickeningPushforwardFullyFaithful i
    (IsThickening.c_locallySurjective (i := i))
  have hinj : Function.Injective (fun f : (i _*).obj ((i ^*).obj F') ⟶
      (i _*).obj ((i ^*).obj F') => η ≫ f) := by
    intro f g hfg
    have hpre : ff.preimage f = ff.preimage g := by
      apply (adj.homEquiv F' ((i ^*).obj F')).injective
      simpa only [Adjunction.homEquiv_unit, ff.map_preimage] using hfg
    simpa only [ff.map_preimage] using congrArg (fun f => (i _*).map f) hpre
  have htj : t ≫ j = 𝟙 _ := by
    apply hinj
    change η ≫ (t ≫ j) = η ≫ 𝟙 _
    rw (config := { transparency := .all }) [← Category.assoc, hpt, Category.comp_id]
    exact image.fac η
  letI : Epi j := epi_of_epi_fac htj
  change Epi η
  have hfac : p ≫ j = η := image.fac η
  rw (config := { transparency := .all }) [← hfac]
  infer_instance

/-- The kernel-ideal action on `ℱ'` factors through the pullback-pushforward unit. -/
theorem action_comp_unit [IsFirstOrderThickening i] (F' : X'.Modules) :
    action (kernelIdealSubobject i) F' ≫
      (pullbackPushforwardAdjunction i).unit.app F' = 0 := by
  rw (config := { transparency := .all }) [← action_naturality (kernelIdealSubobject i)
      ((pullbackPushforwardAdjunction i).unit.app F'),
    idealMul_action_pushforward_zero i ((i ^*).obj F'), comp_zero]

/-- The kernel-ideal action `ℐ ⊗ ℱ' ⟶ ℱ'` factors through `ℐℱ'`. -/
def actionToIdealMul [IsFirstOrderThickening i] (F' : X'.Modules) :
    kernelIdealSheaf i ⊗ F' ⟶ idealMul i F' :=
  kernel.lift ((pullbackPushforwardAdjunction i).unit.app F')
    (action (kernelIdealSubobject i) F') (action_comp_unit i F')

/-- Factoring the kernel-ideal action through `ℐℱ'` recovers the action into `ℱ'`. -/
theorem actionToIdealMul_comp_ι [IsFirstOrderThickening i] (F' : X'.Modules) :
    actionToIdealMul i F' ≫ idealMulι i F' = action (kernelIdealSubobject i) F' :=
  kernel.lift_ι _ _ _

/-- The image inclusion of the kernel-ideal action is killed by the unit of `ℱ'`. -/
theorem action_image_ι_comp_unit [IsFirstOrderThickening i] (F' : X'.Modules) :
    image.ι (action (kernelIdealSubobject i) F') ≫
      (pullbackPushforwardAdjunction i).unit.app F' = 0 := by
  apply (cancel_epi (factorThruImage (action (kernelIdealSubobject i) F'))).mp
  rw [← Category.assoc, image.fac, comp_zero, action_comp_unit]

/-- The comparison from the image of the kernel-ideal action to `ℐℱ'`. -/
def imageToIdealMul [IsFirstOrderThickening i] (F' : X'.Modules) :
    image (action (kernelIdealSubobject i) F') ⟶ idealMul i F' :=
  kernel.lift ((pullbackPushforwardAdjunction i).unit.app F')
    (image.ι (action (kernelIdealSubobject i) F')) (action_image_ι_comp_unit i F')

/-- Along a first-order thickening, the image of `ℐ ⊗ ℱ' ⟶ ℱ'` is `ℐℱ'`. -/
instance instIsIso_imageToIdealMul [IsFirstOrderThickening i] {F' : X'.Modules} :
    IsIso (imageToIdealMul i F') := by
  let a := action (kernelIdealSubobject i) F'
  let η := (pullbackPushforwardAdjunction i).unit.app F'
  let Q := cokernel a
  have hQ : action (kernelIdealSubobject i) Q = 0 := by
    apply (cancel_epi ((tensorLeft (kernelIdealSheaf i)).map (cokernel.π a))).mp
    rw (config := { transparency := .all }) [comp_zero,
      action_naturality (kernelIdealSubobject i) (cokernel.π a)]
    exact cokernel.condition a
  have hQann := (kernelIdeal_action_eq_zero_iff i Q).mp hQ
  let t : (i _*).obj ((i ^*).obj F') ⟶ Q :=
    (i _*).map ((i ^*).map (cokernel.π a)) ≫
      ScalarDescent.unitInv i Q hQann
  have hfac : η ≫ t = cokernel.π a := by
    dsimp only [t, η]
    rw (config := { transparency := .all }) [← Category.assoc, (pullbackPushforwardAdjunction i).unit_naturality,
      Category.assoc, ScalarDescent.unit_comp_unitInv i Q hQann, Category.comp_id]
  -- The quotient map kills the reduction kernel, giving the reverse image inclusion.
  let S := ShortComplex.mk a η (action_comp_unit i F')
  change IsIso (imageToKernel' S.f S.g S.zero)
  apply S.exact_iff_isIso_imageToKernel'.mp
  rw (config := { transparency := .all }) [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  change kernel.ι η ≫ cokernel.π a = 0
  rw (config := { transparency := .all }) [← hfac, ← Category.assoc, kernel.condition, zero_comp]

/-- The reduction kernel is annihilated by the kernel of the structure-sheaf map along a
first-order thickening. -/
theorem idealMul_annihilated [IsFirstOrderThickening i] (F' : X'.Modules) :
    SheafOfModules.IsAnnihilatedByKernel (toRingCatSheafHom i) (idealMul i F') := by
  have hI : SheafOfModules.IsAnnihilatedByKernel (toRingCatSheafHom i)
      (kernelIdealSheaf i) := by
    intro U r m hr
    apply KernelIdeal.ιApp_injective (commRingSheafPushforwardMap i) U
    change (kernelIdealι i).val.app U (r • m) = (kernelIdealι i).val.app U 0
    rw (config := { transparency := .all }) [map_smul, map_zero]
    change (show X'.sheaf.obj.obj U from r) * KernelIdeal.ιApp (commRingSheafPushforwardMap i) U m = 0
    obtain ⟨s, hs⟩ := (KernelIdeal.mem_sectionIdeal_iff
      (commRingSheafPushforwardMap i) U r).mp hr
    rw (config := { transparency := .all }) [← hs]
    exact KernelIdeal.ιApp_mul_ιApp_eq_zero (commRingSheafPushforwardMap i)
      (IsFirstOrderThickening.square_zero (i := i)) U s m
  have hT : action (kernelIdealSubobject i) (kernelIdealSheaf i ⊗ F') = 0 := by
    apply (cancel_epi (α_ (kernelIdealSheaf i) (kernelIdealSheaf i) F').hom).mp
    rw (config := { transparency := .all }) [idealMul_action_tensorRight, (kernelIdeal_action_eq_zero_iff i _).mpr hI,
      MonoidalPreadditive.zero_whiskerRight, comp_zero]
  have hfac : factorThruImage (action (kernelIdealSubobject i) F') ≫ imageToIdealMul i F' =
      actionToIdealMul i F' := by
    letI : Mono (idealMulι i F') := inferInstanceAs
      (Mono (kernel.ι ((pullbackPushforwardAdjunction i).unit.app F')))
    apply (cancel_mono (idealMulι i F')).mp
    simp only [Category.assoc, imageToIdealMul, actionToIdealMul, idealMulι,
      kernel.lift_ι, image.fac]
  letI : Epi (actionToIdealMul i F') := by
    rw [← hfac]
    infer_instance
  apply (kernelIdeal_action_eq_zero_iff i _).mp
  apply (cancel_epi ((tensorLeft (kernelIdealSheaf i)).map (actionToIdealMul i F'))).mp
  rw (config := { transparency := .all }) [comp_zero,
    action_naturality (kernelIdealSubobject i) (actionToIdealMul i F'), hT, zero_comp]

/-- The explicit inverse to reduction on ideal multiples is obtained by scalar descent. -/
def idealMulUnitInv [IsFirstOrderThickening i] (F' : X'.Modules) :
    (i _*).obj (idealMulRestrict i F') ⟶ idealMul i F' :=
  ScalarDescent.unitInv i (idealMul i F') (idealMul_annihilated i F')

/-- Reduction followed by its supplied inverse is the identity on ideal multiples. -/
theorem unit_comp_idealMulUnitInv [IsFirstOrderThickening i] (F' : X'.Modules) :
    (pullbackPushforwardAdjunction i).unit.app (idealMul i F') ≫ idealMulUnitInv i F' =
      𝟙 (idealMul i F') :=
  ScalarDescent.unit_comp_unitInv i (idealMul i F') (idealMul_annihilated i F')

/-- The supplied inverse followed by reduction is the identity on pushed-forward reduced
ideal multiples. -/
theorem idealMulUnitInv_comp_unit [IsFirstOrderThickening i] (F' : X'.Modules) :
    idealMulUnitInv i F' ≫ (pullbackPushforwardAdjunction i).unit.app (idealMul i F') =
      𝟙 ((i _*).obj (idealMulRestrict i F')) :=
  ScalarDescent.unitInv_comp_unit i (idealMul i F') (idealMul_annihilated i F')

/-- Along a first-order thickening, reduction is invertible on ideal multiples. -/
instance instIsIso_unit_app_idealMul [IsFirstOrderThickening i] {F' : X'.Modules} :
    IsIso ((pullbackPushforwardAdjunction i).unit.app (idealMul i F')) :=
  ⟨⟨idealMulUnitInv i F', unit_comp_idealMulUnitInv i F',
    idealMulUnitInv_comp_unit i F'⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison `Hom_{𝒪_X}(i^* ℱ', ℐ𝒢'_X) ≃ Hom_{𝒪_{X'}}(ℱ', ℐ𝒢')`. -/
def homIdealMulEquiv [IsFirstOrderThickening i] (F' G' : X'.Modules) :
    ((i^*).obj F' ⟶ idealMulRestrict i G') ≃ (F' ⟶ idealMul i G') where
  toFun α :=
    (pullbackPushforwardAdjunction i).homEquiv F' (idealMulRestrict i G') α ≫
      idealMulUnitInv i G'
  invFun β :=
    ((pullbackPushforwardAdjunction i).homEquiv F' (idealMulRestrict i G')).symm
      (β ≫ (pullbackPushforwardAdjunction i).unit.app (idealMul i G'))
  left_inv := by
    intro α
    simp only [Category.assoc, idealMulUnitInv_comp_unit, Category.comp_id,
      Equiv.symm_apply_apply]
  right_inv := by
    intro β
    simp only [Equiv.apply_symm_apply, Category.assoc, unit_comp_idealMulUnitInv,
      Category.comp_id]

/-- The forward map of `homIdealMulEquiv` is unit-adjunction followed by the inverse unit on
`ℐ𝒢'`. -/
theorem homIdealMulEquiv_apply [IsFirstOrderThickening i] {F' G' : X'.Modules}
    (α : (i^*).obj F' ⟶ idealMulRestrict i G') :
    homIdealMulEquiv i F' G' α =
      (pullbackPushforwardAdjunction i).homEquiv F' (idealMulRestrict i G') α ≫
        idealMulUnitInv i G' := rfl

namespace ModuleExtension

set_option backward.isDefEq.respectTransparency false in
/-- The canonical mixed-scalar extension `0 ⟶ ℐℱ' ⟶ ℱ' ⟶ i_* i^* ℱ' ⟶ 0`. -/
def ofPullback [IsFirstOrderThickening i] (F' : X'.Modules) : ModuleExtension i :=
  mk (idealMulRestrict i F') ((i^*).obj F') F'
    (idealMulUnitInv i F' ≫
      idealMulι i F')
    ((pullbackPushforwardAdjunction i).unit.app F')
    (by rw [Category.assoc, idealMul_comp_unit i F', comp_zero])
    (by
      letI : IsIso (idealMulUnitInv i F') :=
        ⟨⟨(pullbackPushforwardAdjunction i).unit.app (idealMul i F'),
          idealMulUnitInv_comp_unit i F', unit_comp_idealMulUnitInv i F'⟩⟩
      letI := instEpi_unit_app i (F' := F')
      refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
      · apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
        have h : kernel.lift ((pullbackPushforwardAdjunction i).unit.app F')
            (idealMulUnitInv i F' ≫ idealMulι i F')
            (by rw [Category.assoc, idealMul_comp_unit i F', comp_zero]) =
              idealMulUnitInv i F' := by
          apply (cancel_mono (CategoryTheory.Limits.kernel.ι
            ((pullbackPushforwardAdjunction i).unit.app F'))).mp
          exact CategoryTheory.Limits.kernel.lift_ι _ _ _
        rw [h]
        infer_instance
      · change Mono (idealMulUnitInv i F' ≫ idealMulι i F')
        dsimp only [idealMulι]
        infer_instance
      · exact instEpi_unit_app i)

/-- The middle term of `ofPullback i F'` is `ℱ'`. -/
theorem ofPullback_middle [IsFirstOrderThickening i] (F' : X'.Modules) :
    (ofPullback i F').middle = F' := rfl

/-- The kernel of `ofPullback i F'` is `idealMulRestrict i F'`. -/
theorem ofPullback_kernel [IsFirstOrderThickening i] (F' : X'.Modules) :
    (ofPullback i F').kernel = idealMulRestrict i F' := rfl

/-- The cokernel of `ofPullback i F'` is `i^* ℱ'`. -/
theorem ofPullback_cokernel [IsFirstOrderThickening i] (F' : X'.Modules) :
    (ofPullback i F').cokernel = (i^*).obj F' := rfl

/-- The projection of `ofPullback i F'` is the pullback-pushforward unit of `ℱ'`. -/
theorem ofPullback_π [IsFirstOrderThickening i] (F' : X'.Modules) :
    (ofPullback i F').π = (pullbackPushforwardAdjunction i).unit.app F' := rfl

end ModuleExtension

end AlgebraicGeometry.RingedSpace.Hom
