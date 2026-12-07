module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallySurjective

/-!
# Infinitesimal maps for mixed-scalar extensions

This module constructs the kernel-action descent and the canonical infinitesimal map associated to
a mixed-scalar extension on a locally surjective square-zero thickening.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

set_option backward.privateInPublic true

universe u v w

namespace SheafOfModules.RingedSite
namespace FirstOrderThickening

section ExtensionAction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}} {π : 𝒪' ⟶ 𝒪}

variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- On pure local tensors, the kernel-ideal action is scalar multiplication. -/
private theorem kernelAction_tensorSection
    (M : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪') (U : Cᵒᵖ)
    (f : (KernelIdeal.sheaf π).val.obj U) (s : M.val.obj U) :
    (IdealSheaf.action (KernelIdeal.subobject π) M).val.app U
      (tensorSection 𝒪' U f s) = KernelIdeal.ιApp π U f • s := by
  rw [IdealSheaf.action_tensorSection]
  change (λ_ M).hom.val.app U
    (((unitIsoTensorUnit (J := J) (𝒪 := 𝒪')).hom ▷ M).val.app U
      (tensorSection 𝒪' U (KernelIdeal.ιApp π U f) s)) = _
  rw [show ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪')).hom ▷ M).val.app U
      (tensorSection 𝒪' U (KernelIdeal.ιApp π U f) s) =
      tensorSection 𝒪' U
        ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪')).hom.val.app U
          (KernelIdeal.ιApp π U f)) s by
    simpa using tensorSection_naturality 𝒪'
      (unitIsoTensorUnit (J := J) (𝒪 := 𝒪')).hom (𝟙 M) U
      (KernelIdeal.ιApp π U f) s]
  exact tensorSection_leftUnitor 𝒪' U (KernelIdeal.ιApp π U f) s

/-- The kernel ideal acts trivially on every module restricted from the target ring. -/
private theorem kernelAction_restriction
    (N : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    IdealSheaf.action (KernelIdeal.subobject π) ((restrictionAlong π).obj N) = 0 := by
  apply tensorSection_hom_ext 𝒪'
  intro U f s
  change (IdealSheaf.action (KernelIdeal.subobject π)
    ((restrictionAlong π).obj N)).val.app U (tensorSection 𝒪' U f s) = 0
  rw [kernelAction_tensorSection]
  change (π.hom.app U).hom (KernelIdeal.ιApp π U f) •
    (show N.val.obj U from s) = 0
  rw [show (π.hom.app U).hom (KernelIdeal.ιApp π U f) = 0 from
    KernelIdeal.ιApp_mem_sectionIdeal π U f, zero_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The kernel-ideal action on the middle term is killed by the quotient map. -/
theorem action_comp_p (E : Extension π) :
    IdealSheaf.action (KernelIdeal.subobject π) E.middle ≫ E.p = 0 := by
  rw [← IdealSheaf.action_naturality, kernelAction_restriction, comp_zero]

/-- The kernel-ideal action on the middle term, lifted through the kernel of the quotient map. -/
noncomputable def actionLift (E : Extension π) :
    moduleTensor (KernelIdeal.sheaf π) E.middle ⟶
      (restrictionAlong π).obj E.kernel :=
  have := E.shortExact.mono_f
  E.shortExact.exact.lift
    (IdealSheaf.action (KernelIdeal.subobject π) E.middle) (action_comp_p E)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted action vanishes after precomposition with the tensor of the inclusion. -/
theorem tensorι_comp_actionLift (E : Extension π) :
    (tensorLeft (KernelIdeal.sheaf π)).map E.ι ≫ actionLift E = 0 := by
  letI := E.shortExact.mono_f
  apply (cancel_mono E.ι).1
  rw [Category.assoc, actionLift, E.shortExact.exact.lift_f,
    IdealSheaf.action_naturality, kernelAction_restriction]

/-- Tensoring the quotient map with the kernel ideal yields an epimorphism. -/
theorem tensor_p_epi (E : Extension π) :
    Epi ((shortComplex E).map (tensorLeft (KernelIdeal.sheaf π))).g := by
  letI := E.shortExact.epi_g
  change Epi ((tensorLeft (KernelIdeal.sheaf π)).map E.p)
  infer_instance

/-- The sequence obtained by tensoring a mixed-scalar extension with the kernel ideal is exact. -/
theorem tensorSequence_exact (E : Extension π) :
    ((shortComplex E).map (tensorLeft (KernelIdeal.sheaf π))).Exact := by
  exact E.shortExact.exact.map_of_epi_of_preservesCokernel
    (tensorLeft (KernelIdeal.sheaf π)) E.shortExact.epi_g inferInstance

/-- The source-ring-linear infinitesimal comparison before descending the kernel ideal. -/
noncomputable def infMapPushforward (E : Extension π) :
    moduleTensor (KernelIdeal.sheaf π) ((restrictionAlong π).obj E.quot) ⟶
      (restrictionAlong π).obj E.kernel :=
  have := tensor_p_epi E
  (tensorSequence_exact E).desc (actionLift E) (tensorι_comp_actionLift E)

set_option backward.isDefEq.respectTransparency false in
/-- The local formula for the source-ring-linear infinitesimal comparison. -/
theorem infMapPushforward_spec (E : Extension π) (U : Cᵒᵖ)
    (f : (KernelIdeal.sheaf π).val.obj U)
    (s : ((restrictionAlong π).obj E.quot).val.obj U)
    (s' : E.middle.val.obj U)
    (hs : (E.p.val.app U).hom s' = s) :
    (E.ι.val.app U).hom
        (((infMapPushforward E).val.app U).hom (tensorSection 𝒪' U f s)) =
      KernelIdeal.ιApp π U f • s' := by
  letI := E.shortExact.mono_f
  letI := tensor_p_epi E
  have hdesc : (tensorLeft (KernelIdeal.sheaf π)).map E.p ≫
      infMapPushforward E = actionLift E :=
    (tensorSequence_exact E).g_desc (actionLift E) (tensorι_comp_actionLift E)
  have hcomp : ((tensorLeft (KernelIdeal.sheaf π)).map E.p ≫
      infMapPushforward E) ≫ E.ι =
      IdealSheaf.action (KernelIdeal.subobject π) E.middle := by
    rw [hdesc, actionLift, E.shortExact.exact.lift_f]
  have h := congrArg (fun k ↦ k.val.app U (tensorSection 𝒪' U f s')) hcomp
  change (E.ι.val.app U)
    ((infMapPushforward E).val.app U
      (((tensorLeft (KernelIdeal.sheaf π)).map E.p).val.app U
        (tensorSection 𝒪' U f s'))) = _ at h
  have ht : (((tensorLeft (KernelIdeal.sheaf π)).map E.p).val.app U).hom
      (tensorSection 𝒪' U f s') = tensorSection 𝒪' U f s := by
    change (((KernelIdeal.sheaf π) ◁ E.p).val.app U).hom
      (tensorSection 𝒪' U f s') = tensorSection 𝒪' U f s
    simpa [hs] using tensorSection_naturality 𝒪' (𝟙 (KernelIdeal.sheaf π)) E.p U f s'
  rw [ht] at h
  exact h.trans (kernelAction_tensorSection E.middle U f s')

end ExtensionAction

section KernelModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{w}} {π : 𝒪' ⟶ 𝒪}

variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]

/-- The kernel ideal regarded as an 𝒪-module after square-zero descent. -/
noncomputable abbrev idealModule (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  hπ.targetModule (KernelIdeal.quotientComparison_isIso π)

/-- The underlying additive map from the descended kernel module to the kernel ideal sheaf. -/
noncomputable def restrictIdealModuleHom_toPresheaf (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] :
    ((restrictionAlong π).obj (idealModule hπ)).val.presheaf ⟶
      (KernelIdeal.sheaf π).val.presheaf :=
  (hπ.targetModuleForgetIso (KernelIdeal.quotientComparison_isIso π)).hom.hom

/-- The underlying additive inverse map from the kernel ideal sheaf to the descended module. -/
noncomputable def restrictIdealModuleInv_toPresheaf (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] :
    (KernelIdeal.sheaf π).val.presheaf ⟶
      ((restrictionAlong π).obj (idealModule hπ)).val.presheaf :=
  (hπ.targetModuleForgetIso (KernelIdeal.quotientComparison_isIso π)).inv.hom

/-- The forward additive comparison is linear over the source ring sheaf. -/
theorem restrictIdealModuleHom_smul (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (U : Cᵒᵖ)
    (r : (ringSheaf J 𝒪').obj.obj U)
    (m : ((restrictionAlong π).obj (idealModule hπ)).val.obj U) :
    (restrictIdealModuleHom_toPresheaf hπ).app U (r • m) =
      r • (restrictIdealModuleHom_toPresheaf hπ).app U m :=
  hπ.targetModuleRestrictHom_smul (KernelIdeal.quotientComparison_isIso π) U r m

/-- The inverse additive comparison is linear over the source ring sheaf. -/
theorem restrictIdealModuleInv_smul (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (U : Cᵒᵖ)
    (r : (ringSheaf J 𝒪').obj.obj U)
    (m : (KernelIdeal.sheaf π).val.obj U) :
    (restrictIdealModuleInv_toPresheaf hπ).app U (r • m) =
      r • (restrictIdealModuleInv_toPresheaf hπ).app U m :=
  hπ.targetModuleRestrictInv_smul (KernelIdeal.quotientComparison_isIso π) U r m

/-- The source-ring-linear map from the descended kernel module to the kernel ideal sheaf. -/
noncomputable def restrictIdealModuleHom (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] :
    (restrictionAlong π).obj (idealModule hπ) ⟶ KernelIdeal.sheaf π :=
  (hπ.targetModuleRestrictIso (KernelIdeal.quotientComparison_isIso π)).hom

/-- The inverse source-ring-linear map from the kernel ideal sheaf to the descended module. -/
noncomputable def restrictIdealModuleInv (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] :
    KernelIdeal.sheaf π ⟶ (restrictionAlong π).obj (idealModule hπ) :=
  (hπ.targetModuleRestrictIso (KernelIdeal.quotientComparison_isIso π)).inv

/-- The forward and inverse comparisons compose to the identity on the restricted descended module. -/
theorem restrictIdealModuleHom_inv_id (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] :
    restrictIdealModuleHom hπ ≫ restrictIdealModuleInv hπ = 𝟙 _ :=
  (hπ.targetModuleRestrictIso (KernelIdeal.quotientComparison_isIso π)).hom_inv_id

/-- The inverse and forward comparisons compose to the identity on the kernel ideal sheaf. -/
theorem restrictIdealModuleInv_hom_id (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] :
    restrictIdealModuleInv hπ ≫ restrictIdealModuleHom hπ = 𝟙 _ :=
  (hπ.targetModuleRestrictIso (KernelIdeal.quotientComparison_isIso π)).inv_hom_id

/-- Restriction of scalars of the descended kernel module recovers the kernel ideal sheaf. -/
noncomputable def restrictIdealModuleIso (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] :
    (restrictionAlong π).obj (idealModule hπ) ≅ KernelIdeal.sheaf π :=
  hπ.targetModuleRestrictIso (KernelIdeal.quotientComparison_isIso π)

end KernelModule

section ExtensionTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}} {π : 𝒪' ⟶ 𝒪}

variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]

private abbrev tensorComparisonReverseTarget (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) :=
  moduleTensor ((restrictionAlong π).obj (idealModule hπ))
    ((restrictionAlong π).obj E.quot)

private def tensorComparisonReversePair (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) (U : Cᵒᵖ) :
    (idealModule hπ).val.obj U →+ E.quot.val.obj U →+
      (tensorComparisonReverseTarget hπ E).val.obj U :=
  let t := tensorSectionLinear 𝒪' ((restrictionAlong π).obj (idealModule hπ))
    ((restrictionAlong π).obj E.quot) U
  { toFun x := (t x).toAddMonoidHom
    map_zero' := by ext y; exact congrArg (fun f ↦ f y) t.map_zero
    map_add' := by intro x y; ext z; exact congrArg (fun f ↦ f z) (t.map_add x y) }

private def tensorComparisonReverseBalanced (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) : Prop :=
  ∀ U (r : 𝒪.obj.obj U) (x : (idealModule hπ).val.obj U) (y : E.quot.val.obj U),
    tensorComparisonReversePair hπ E U (r • x) y =
      tensorComparisonReversePair hπ E U x (r • y)

private def tensorComparisonReverseApp (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π)
    (p : tensorComparisonReverseBalanced hπ E) (U : Cᵒᵖ) :=
  TensorProduct.liftAddHom (tensorComparisonReversePair hπ E U) (p U)

private def tensorComparisonReversePresheafLaws (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π)
    (p : tensorComparisonReverseBalanced hπ E) : Prop :=
  (∀ U (r : 𝒪'.obj.obj U)
      (x : ((PresheafOfModules.restrictScalars (ringSheafMap π).hom).obj
        (PresheafOfModules.Monoidal.tensorObj (idealModule hπ).val E.quot.val)).obj U),
    tensorComparisonReverseApp hπ E p U (r • x) =
      r • tensorComparisonReverseApp hπ E p U x) ∧
  (∀ U V (f : U ⟶ V)
      (x : ((PresheafOfModules.restrictScalars (ringSheafMap π).hom).obj
        (PresheafOfModules.Monoidal.tensorObj (idealModule hπ).val E.quot.val)).obj U),
    tensorComparisonReverseApp hπ E p V
        ((((PresheafOfModules.restrictScalars (ringSheafMap π).hom).obj
          (PresheafOfModules.Monoidal.tensorObj (idealModule hπ).val E.quot.val)).map f) x) =
      ((tensorComparisonReverseTarget hπ E).val.map f)
        (tensorComparisonReverseApp hπ E p U x))

set_option backward.isDefEq.respectTransparency false in
/-- The reverse pure-tensor assignment is balanced over quotient scalars and commutes with
restriction; balance is checked after locally lifting those scalars through the projection. -/
private theorem tensorComparison_idealInv_wellDefined (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) :
    tensorComparisonReverseBalanced hπ E ∧
      ∀ p : tensorComparisonReverseBalanced hπ E,
        tensorComparisonReversePresheafLaws hπ E p := by
  have hbal : tensorComparisonReverseBalanced hπ E := by
    intro U r x y
    let T := tensorComparisonReverseTarget hπ E
    apply T.isSheaf.isSeparated _ _ (Presheaf.imageSieve_mem J π.hom r)
    rintro V i ⟨r', hr'⟩
    change T.val.map i.op (tensorSection 𝒪' U (r • x) y) =
      T.val.map i.op (tensorSection 𝒪' U x (r • y))
    rw [tensorSection_map, tensorSection_map]
    change tensorSection 𝒪' (F := (restrictionAlong π).obj (idealModule hπ))
        (G := (restrictionAlong π).obj E.quot) (Opposite.op V)
        ((idealModule hπ).val.map i.op (r • x)) (E.quot.val.map i.op y) =
      tensorSection 𝒪' (F := (restrictionAlong π).obj (idealModule hπ))
        (G := (restrictionAlong π).obj E.quot) (Opposite.op V)
        ((idealModule hπ).val.map i.op x) (E.quot.val.map i.op (r • y))
    rw [(idealModule hπ).val.map_smul, E.quot.val.map_smul]
    erw [← hr']
    change tensorSectionLinear 𝒪' ((restrictionAlong π).obj (idealModule hπ))
        ((restrictionAlong π).obj E.quot) (Opposite.op V)
        (r' • ((restrictionAlong π).obj (idealModule hπ)).val.map i.op x)
        (((restrictionAlong π).obj E.quot).val.map i.op y) =
      tensorSectionLinear 𝒪' ((restrictionAlong π).obj (idealModule hπ))
        ((restrictionAlong π).obj E.quot) (Opposite.op V)
        (((restrictionAlong π).obj (idealModule hπ)).val.map i.op x)
        (r' • ((restrictionAlong π).obj E.quot).val.map i.op y)
    rw [map_smul, LinearMap.smul_apply, map_smul]
  refine ⟨hbal, ?_⟩
  intro p
  constructor
  · intro U r x
    change tensorComparisonReverseApp hπ E p U
        (((ringSheafMap π).hom.app U).hom r •
          (show (PresheafOfModules.Monoidal.tensorObj
            (idealModule hπ).val E.quot.val).obj U from x)) =
      r • tensorComparisonReverseApp hπ E p U x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
        have ht := TensorProduct.smul_tmul' (R := 𝒪.obj.obj U) (R' := 𝒪.obj.obj U)
          ((π.hom.app U).hom r) x y
        erw [ht]
        change tensorSectionLinear 𝒪' ((restrictionAlong π).obj (idealModule hπ))
            ((restrictionAlong π).obj E.quot) U
            (r • (show ((restrictionAlong π).obj (idealModule hπ)).val.obj U from x)) y =
          r • tensorSectionLinear 𝒪' ((restrictionAlong π).obj (idealModule hπ))
            ((restrictionAlong π).obj E.quot) U x y
        rw [map_smul, LinearMap.smul_apply]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  · intro U V i x
    change tensorComparisonReverseApp hπ E p V
        (((PresheafOfModules.Monoidal.tensorObj (idealModule hπ).val E.quot.val).map i).hom x) =
      ((tensorComparisonReverseTarget hπ E).val.map i).hom
        (tensorComparisonReverseApp hπ E p U x)
    induction x using TensorProduct.induction_on with
    | zero =>
        rw (config := { transparency := .all }) [map_zero, map_zero]
    | tmul x y =>
        erw [PresheafOfModules.Monoidal.tensorObj_map_tmul]
        exact (tensorSection_map 𝒪'
          (F := (restrictionAlong π).obj (idealModule hπ))
          (G := (restrictionAlong π).obj E.quot) i x y).symm
    | add x y hx hy => simp only [map_add, hx, hy]

private def tensorComparisonReversePresheaf (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) :
    (PresheafOfModules.restrictScalars (ringSheafMap π).hom).obj
        (PresheafOfModules.Monoidal.tensorObj (idealModule hπ).val E.quot.val) ⟶
      (tensorComparisonReverseTarget hπ E).val where
  app U := @ModuleCat.ofHom _ _ _ _ _
    (((PresheafOfModules.restrictScalars (ringSheafMap π).hom).obj
      (PresheafOfModules.Monoidal.tensorObj (idealModule hπ).val E.quot.val)).obj U).isModule
    _ ((tensorComparisonReverseTarget hπ E).val.obj U).isModule
    { toFun := tensorComparisonReverseApp hπ E
        (tensorComparison_idealInv_wellDefined hπ E).1 U
      map_add' := (tensorComparisonReverseApp hπ E
        (tensorComparison_idealInv_wellDefined hπ E).1 U).map_add
      map_smul' := ((tensorComparison_idealInv_wellDefined hπ E).2 (tensorComparison_idealInv_wellDefined hπ E).1).1 U }
  naturality {U V} f := by
    ext x
    exact ((tensorComparison_idealInv_wellDefined hπ E).2 (tensorComparison_idealInv_wellDefined hπ E).1).2 U V f x

/-- The reverse restriction-tensor comparison sends a pure tensor to the pure tensor of the
same sections and descends this balanced assignment through module sheafification. -/
def tensorComparison_idealInv (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) :
    (restrictionAlong π).obj (moduleTensor (idealModule hπ) E.quot) ⟶
      moduleTensor ((restrictionAlong π).obj (idealModule hπ))
      ((restrictionAlong π).obj E.quot) :=
  (restrictionAlong π).map (ModuleSheafification.tensorObjIso 𝒪 (idealModule hπ) E.quot).hom ≫
    (ModuleSheafification.restrictionComponentIso π
      (PresheafOfModules.Monoidal.tensorObj (idealModule hπ).val E.quot.val)).inv ≫
    (moduleSheafificationHomEquiv 𝒪' _ _).symm
      (tensorComparisonReversePresheaf hπ E)

set_option backward.isDefEq.respectTransparency false in
/-- The reverse comparison preserves pure local tensors. -/
private theorem tensorComparison_idealInv_tensorSection
    (hπ : KernelIdeal.IsSquareZero π) [Sheaf.IsLocallySurjective π]
    (E : Extension π) (U : Cᵒᵖ)
    (x : (idealModule hπ).val.obj U) (y : E.quot.val.obj U) :
    (tensorComparison_idealInv hπ E).val.app U (tensorSection 𝒪 U x y) =
      tensorSection 𝒪' U
        (show ((restrictionAlong π).obj (idealModule hπ)).val.obj U from x)
        (show ((restrictionAlong π).obj E.quot).val.obj U from y) := by
  let P := PresheafOfModules.Monoidal.tensorObj (idealModule hπ).val E.quot.val
  let Q := (PresheafOfModules.restrictScalars (ringSheafMap π).hom).obj P
  let e := ModuleSheafification.tensorObjIso 𝒪 (idealModule hπ) E.quot
  let l := (moduleSheafificationHomEquiv 𝒪' Q
    (tensorComparisonReverseTarget hπ E)).symm (tensorComparisonReversePresheaf hπ E)
  have he : e.hom.val.app U (tensorSection 𝒪 U x y) =
      (moduleSheafificationUnitToVal 𝒪 P).app U (x ⊗ₜ[𝒪.obj.obj U] y) := by
    exact congrArg (fun k ↦ k.val.app U
      ((moduleSheafificationUnitToVal 𝒪 P).app U (x ⊗ₜ[𝒪.obj.obj U] y)))
      e.inv_hom_id
  have hl := (moduleSheafificationHomEquiv 𝒪' Q
    (tensorComparisonReverseTarget hπ E)).apply_symm_apply
      (tensorComparisonReversePresheaf hπ E)
  rw [moduleSheafificationHomEquiv_apply] at hl
  change l.val.app U ((ModuleSheafification.restrictionComponentIso π P).inv.val.app U
    (e.hom.val.app U (tensorSection 𝒪 U x y))) = _
  rw [he]
  change l.val.app U
    ((moduleSheafificationUnitToVal 𝒪' Q).app U (x ⊗ₜ[𝒪.obj.obj U] y)) = _
  exact congrArg (fun k ↦ k.app U (x ⊗ₜ[𝒪.obj.obj U] y)) hl

set_option backward.isDefEq.respectTransparency false in
/-- The forward restriction comparison preserves pure local tensors. -/
private theorem restrictionTensor_tensorSection
    (M N : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (U : Cᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    (Restriction.tensorComparison π M N).val.app U
      (tensorSection 𝒪' U
        (show ((restrictionAlong π).obj M).val.obj U from x)
        (show ((restrictionAlong π).obj N).val.obj U from y)) =
      tensorSection 𝒪 U x y := by
  let P := PresheafOfModules.Monoidal.tensorObj
    ((restrictionAlong π).obj M).val ((restrictionAlong π).obj N).val
  let Q := PresheafOfModules.Monoidal.tensorObj M.val N.val
  let f := PresheafOfModules.Restriction.tensorComparison π.hom M.val N.val
  let e := ModuleSheafification.tensorObjIso 𝒪'
    ((restrictionAlong π).obj M) ((restrictionAlong π).obj N)
  have he : e.hom.val.app U
      (tensorSection 𝒪' U
        (show ((restrictionAlong π).obj M).val.obj U from x)
        (show ((restrictionAlong π).obj N).val.obj U from y)) =
      (moduleSheafificationUnitToVal 𝒪' P).app U
        ((show ((restrictionAlong π).obj M).val.obj U from x) ⊗ₜ[𝒪'.obj.obj U]
          (show ((restrictionAlong π).obj N).val.obj U from y)) := by
    exact congrArg (fun k ↦ k.val.app U
      ((moduleSheafificationUnitToVal 𝒪' P).app U
        ((show ((restrictionAlong π).obj M).val.obj U from x) ⊗ₜ[𝒪'.obj.obj U]
          (show ((restrictionAlong π).obj N).val.obj U from y)))) e.inv_hom_id
  have h := ModuleSheafification.homEquiv_mapToRestriction π f
  rw [Adjunction.homEquiv_unit] at h
  have hu := congrArg (fun k ↦ k.app U
    ((show ((restrictionAlong π).obj M).val.obj U from x) ⊗ₜ[𝒪'.obj.obj U]
      (show ((restrictionAlong π).obj N).val.obj U from y))) h
  change (ModuleSheafification.mapToRestriction π f).val.app U
      ((moduleSheafificationUnitToVal 𝒪' P).app U
        ((show ((restrictionAlong π).obj M).val.obj U from x) ⊗ₜ[𝒪'.obj.obj U]
          (show ((restrictionAlong π).obj N).val.obj U from y))) =
    (moduleSheafificationUnitToVal 𝒪 Q).app U
      ((PresheafOfModules.Restriction.tensorComparisonApp π.hom M.val N.val U).hom
        ((show ((restrictionAlong π).obj M).val.obj U from x) ⊗ₜ[𝒪'.obj.obj U]
          (show ((restrictionAlong π).obj N).val.obj U from y))) at hu
  have ht : (PresheafOfModules.Restriction.tensorComparisonApp π.hom M.val N.val U).hom
      ((show ((restrictionAlong π).obj M).val.obj U from x) ⊗ₜ[𝒪'.obj.obj U]
        (show ((restrictionAlong π).obj N).val.obj U from y)) =
      x ⊗ₜ[𝒪.obj.obj U] y :=
    PresheafOfModules.Restriction.tensorComparisonApp_tmul π.hom M.val N.val U x y
  rw [ht] at hu
  change (ModuleSheafification.tensorObjIso 𝒪 M N).inv.val.app U
    ((ModuleSheafification.mapToRestriction π f).val.app U
      (e.hom.val.app U (tensorSection 𝒪' U _ _))) = _
  rw [he, hu]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Maps from a restricted tensor sheaf are determined by pure local tensors. -/
private theorem restrictionTensor_hom_ext
    (M N : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    {H : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪'}
    {f g : (restrictionAlong π).obj (moduleTensor M N) ⟶ H}
    (h : ∀ U (x : M.val.obj U) (y : N.val.obj U),
      f.val.app U (tensorSection 𝒪 U x y) = g.val.app U (tensorSection 𝒪 U x y)) :
    f = g := by
  apply SheafOfModules.hom_ext
  ext U t
  obtain ⟨S, hS, hrep⟩ := tensorSection_locally_sum 𝒪 M N U t
  apply H.isSheaf.isSeparated _ _ hS
  intro V i hi
  change H.val.map i.op (f.val.app U t) = H.val.map i.op (g.val.app U t)
  rw [← PresheafOfModules.naturality_apply f.val,
    ← PresheafOfModules.naturality_apply g.val]
  change f.val.app (Opposite.op V) ((moduleTensor M N).val.map i.op t) =
    g.val.app (Opposite.op V) ((moduleTensor M N).val.map i.op t)
  obtain ⟨l, hl⟩ := hrep i hi
  rw [hl]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact h _ p.1 p.2

set_option backward.isDefEq.respectTransparency false in
/-- The two restriction-tensor comparisons are mutually inverse. -/
theorem tensorComparison_idealInv_laws (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) :
    Restriction.tensorComparison π (idealModule hπ) E.quot ≫
        tensorComparison_idealInv hπ E = 𝟙 _ ∧
      tensorComparison_idealInv hπ E ≫
        Restriction.tensorComparison π (idealModule hπ) E.quot = 𝟙 _ := by
  constructor
  · apply tensorSection_hom_ext 𝒪'
    intro U x y
    change (tensorComparison_idealInv hπ E).val.app U
      ((Restriction.tensorComparison π (idealModule hπ) E.quot).val.app U
        (tensorSection 𝒪' U x y)) = tensorSection 𝒪' U x y
    rw [restrictionTensor_tensorSection, tensorComparison_idealInv_tensorSection]
  · apply restrictionTensor_hom_ext (idealModule hπ) E.quot
    intro U x y
    change (Restriction.tensorComparison π (idealModule hπ) E.quot).val.app U
      ((tensorComparison_idealInv hπ E).val.app U (tensorSection 𝒪 U x y)) =
        tensorSection 𝒪 U x y
    rw [tensorComparison_idealInv_tensorSection, restrictionTensor_tensorSection]

/-- Restriction of scalars through a locally surjective square-zero projection commutes with
tensoring the descended kernel module and the quotient module. -/
def tensorComparison_idealIso (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) :
    moduleTensor ((restrictionAlong π).obj (idealModule hπ))
      ((restrictionAlong π).obj E.quot) ≅
      (restrictionAlong π).obj (moduleTensor (idealModule hπ) E.quot) where
  hom := Restriction.tensorComparison π (idealModule hπ) E.quot
  inv := tensorComparison_idealInv hπ E
  hom_inv_id := (tensorComparison_idealInv_laws hπ E).1
  inv_hom_id := (tensorComparison_idealInv_laws hπ E).2

/-- After square-zero descent, the restriction tensor comparison for the kernel module and quotient
module is an isomorphism. -/
theorem tensorComparison_ideal_isIso (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) :
    IsIso (Restriction.tensorComparison π (idealModule hπ) E.quot) :=
  (tensorComparison_idealIso hπ E).isIso_hom

/-- The canonical target-ring-linear infinitesimal map associated to a mixed-scalar extension. -/
noncomputable def infMap (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) :
    moduleTensor (idealModule hπ) E.quot ⟶ E.kernel :=
  (restrictHomEquivOfIsLocallySurjective (ringSheafMap π)
      (moduleTensor (idealModule hπ) E.quot) E.kernel).symm
    ((tensorComparison_idealIso hπ E).inv ≫
      moduleTensorMap (restrictIdealModuleIso hπ).hom (𝟙 _) ≫
      infMapPushforward E)

set_option backward.isDefEq.respectTransparency false in
/-- The local formula characterizing the target-ring-linear infinitesimal map. -/
theorem infMap_spec (hπ : KernelIdeal.IsSquareZero π)
    [Sheaf.IsLocallySurjective π] (E : Extension π) (U : Cᵒᵖ)
    (f : (idealModule hπ).val.obj U) (s : E.quot.val.obj U)
    (s' : E.middle.val.obj U) (hs : (E.p.val.app U).hom s' = s)
    (k : E.kernel.val.obj U)
    (hk : (E.ι.val.app U).hom k =
      KernelIdeal.ιApp π U (((restrictIdealModuleIso hπ).hom.val.app U).hom f) • s') :
    ((infMap hπ E).val.app U).hom (tensorSection 𝒪 U f s) = k := by
  letI : Mono E.ι := E.shortExact.mono_f
  letI : Presheaf.IsLocallySurjective J (ringSheafMap π).hom :=
    ⟨fun s ↦ Presheaf.imageSieve_mem J π.hom s⟩
  have hr : (restrictionAlong π).map (infMap hπ E) =
      tensorComparison_idealInv hπ E ≫
        moduleTensorMap (restrictIdealModuleIso hπ).hom (𝟙 _) ≫ infMapPushforward E := by
    apply SheafOfModules.hom_ext
    exact (PresheafOfModules.restrictHomEquivOfIsLocallySurjective
      (ringSheafMap π).hom E.kernel.isSheaf).apply_symm_apply _
  have hval := congrArg (fun q ↦ q.val.app U (tensorSection 𝒪 U f s)) hr
  change (infMap hπ E).val.app U (tensorSection 𝒪 U f s) =
    (infMapPushforward E).val.app U
      ((moduleTensorMap (restrictIdealModuleIso hπ).hom (𝟙 _)).val.app U
        ((tensorComparison_idealInv hπ E).val.app U (tensorSection 𝒪 U f s))) at hval
  rw [tensorComparison_idealInv_tensorSection] at hval
  have ht : (moduleTensorMap (restrictIdealModuleIso hπ).hom (𝟙 _)).val.app U
      (tensorSection 𝒪' U
        (show ((restrictionAlong π).obj (idealModule hπ)).val.obj U from f)
        (show ((restrictionAlong π).obj E.quot).val.obj U from s)) =
      tensorSection 𝒪' U ((restrictIdealModuleIso hπ).hom.val.app U f)
        (show ((restrictionAlong π).obj E.quot).val.obj U from s) := by
    simpa using tensorSection_naturality 𝒪' (restrictIdealModuleIso hπ).hom
      (𝟙 ((restrictionAlong π).obj E.quot)) U f s
  rw [ht] at hval
  have hinj : Function.Injective (E.ι.val.app U).hom :=
    (ModuleCat.mono_iff_injective
      ((SheafOfModules.evaluation (ringSheaf J 𝒪') U).map E.ι)).mp inferInstance
  apply hinj
  exact (congrArg (E.ι.val.app U).hom hval).trans
    ((infMapPushforward_spec E U ((restrictIdealModuleIso hπ).hom.val.app U f)
      s s' hs).trans hk.symm)

end ExtensionTensor

end FirstOrderThickening
end SheafOfModules.RingedSite
