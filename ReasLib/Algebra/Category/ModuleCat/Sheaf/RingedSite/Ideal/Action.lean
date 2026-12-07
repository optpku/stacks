module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Actions of ideal sheaves

This file owns the action of an ideal sheaf, and of each of its tensor powers, on module
sheaves over an arbitrary commutative ringed site.  The maps are natural in the module, so
constructions that only use ideal multiplication do not need to import internal Homs or kernels.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.IdealSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

/-- The canonical action `(I : Mod(O)) ⊗ M ⟶ M` induced by the inclusion of an ideal
sheaf into the structure module. -/
@[stacks 0GT5 "ideal-sheaf action"]
noncomputable def action
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    (tensorObj (I : ringedSiteModuleCategory J O) M :
      ringedSiteModuleCategory J O) ⟶ M :=
  (I.arrow ▷ M) ≫
    ((unitIsoTensorUnit (J := J) (𝒪 := O) ▷ᵢ M) ≪≫ λ_ M).hom

/-- The condition that the uncurried ideal-sheaf action `I ⊗ M ⟶ M` is monomorphic. -/
@[stacks 0GT5 "monomorphic ideal-sheaf action"]
abbrev IsActionMono
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) : Prop :=
  Mono (action I M)

/-- Naturality of the ideal-sheaf action in the module variable. -/
@[reassoc]
theorem action_naturality
    (I : Subobject (unitModule J O))
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (f : M ⟶ N) :
    (tensorLeft (I : ringedSiteModuleCategory J O)).map f ≫ action I N =
      action I M ≫ f := by
  change ((I : ringedSiteModuleCategory J O) ◁ f) ≫
      (I.arrow ▷ N) ≫
        ((unitIsoTensorUnit (J := J) (𝒪 := O)).hom ▷ N) ≫ (λ_ N).hom =
    ((I.arrow ▷ M) ≫
      ((unitIsoTensorUnit (J := J) (𝒪 := O)).hom ▷ M) ≫ (λ_ M).hom) ≫ f
  simp only [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- The action of an ideal sheaf, naturally in the module being acted on. -/
@[stacks 0GT5 "ideal-sheaf action natural transformation"]
noncomputable def actionNat
    (I : Subobject (unitModule J O)) :
    tensorLeft (I : ringedSiteModuleCategory J O) ⟶ 𝟭 _ where
  app M := action I M
  naturality _ _ f := action_naturality I f

/-- The component of `actionNat I` at a module sheaf is `action I M`. -/
@[simp]
theorem actionNat_app
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    (actionNat I).app M = action I M := rfl

/-- The action of the `n`th tensor power of an ideal sheaf on a module sheaf.  Degree zero is
the structure-module action, and the successor step first applies the preceding power and then
the ideal action. -/
@[stacks 0GT5 "ideal-power action"]
noncomputable def powerAction
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    (n : ℕ) →
      (tensorObj
        (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M :
          ringedSiteModuleCategory J O) ⟶ M
  | 0 =>
      ((unitIsoTensorUnit (J := J) (𝒪 := O) ▷ᵢ M) ≪≫ λ_ M).hom
  | n + 1 =>
      (α_ (I : ringedSiteModuleCategory J O)
        (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M).hom ≫
        ((I : ringedSiteModuleCategory J O) ◁ powerAction I M n) ≫
        action I M

/-- The zeroth tensor-power action is the canonical structure-module action. -/
theorem powerAction_zero
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    powerAction I M 0 =
      ((unitIsoTensorUnit (J := J) (𝒪 := O) ▷ᵢ M) ≪≫ λ_ M).hom := rfl

/-- The successor tensor-power action is obtained by reassociating and applying one more ideal
action. -/
theorem powerAction_succ
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    powerAction I M (n + 1) =
      (α_ (I : ringedSiteModuleCategory J O)
        (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M).hom ≫
        ((I : ringedSiteModuleCategory J O) ◁ powerAction I M n) ≫
        action I M := rfl

/-- The first tensor-power action agrees with the ideal action after the canonical
`I^⊗1 ≅ I` comparison. -/
theorem powerAction_one
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    powerAction I M 1 =
      ((TensorPower.oneIso O (I : ringedSiteModuleCategory J O)).hom ▷ M) ≫
        action I M := sorry

/-- Naturality of the action of an ideal tensor power in the module variable. -/
@[reassoc]
theorem powerAction_naturality
    (I : Subobject (unitModule J O)) (n : ℕ)
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (f : M ⟶ N) :
    (tensorLeft (TensorPower.sheaf O
        (I : ringedSiteModuleCategory J O) n)).map f ≫ powerAction I N n =
      powerAction I M n ≫ f := by
  induction n with
  | zero =>
      change (unitModule J O ◁ f) ≫
          ((unitIsoTensorUnit (J := J) (𝒪 := O)).hom ▷ N) ≫ (λ_ N).hom =
        (((unitIsoTensorUnit (J := J) (𝒪 := O)).hom ▷ M) ≫ (λ_ M).hom) ≫ f
      simp only [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
  | succ n ih =>
      change ((tensorObj (I : ringedSiteModuleCategory J O)
          (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n)) ◁ f) ≫
          (α_ _ _ N).hom ≫
          ((I : ringedSiteModuleCategory J O) ◁ powerAction I N n) ≫ action I N =
        ((α_ _ _ M).hom ≫
          ((I : ringedSiteModuleCategory J O) ◁ powerAction I M n) ≫ action I M) ≫ f
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
      change ((TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) ◁ f) ≫
        powerAction I N n = powerAction I M n ≫ f at ih
      rw [ih, whiskerLeft_comp_assoc]
      rw [show ((I : ringedSiteModuleCategory J O) ◁ f) ≫ action I N =
        action I M ≫ f from action_naturality I f]
      simp only [Category.assoc]

/-- The action of the `n`th tensor power of an ideal sheaf, naturally in the module. -/
@[stacks 0GT5 "ideal-power action natural transformation"]
noncomputable def powerActionNat
    (I : Subobject (unitModule J O)) (n : ℕ) :
    tensorLeft (TensorPower.sheaf O
      (I : ringedSiteModuleCategory J O) n) ⟶ 𝟭 _ where
  app M := powerAction I M n
  naturality _ _ f := powerAction_naturality I n f

/-- The component of `powerActionNat I n` at `M` is `powerAction I M n`. -/
@[simp]
theorem powerActionNat_app
    (I : Subobject (unitModule J O)) (n : ℕ)
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    (powerActionNat I n).app M = powerAction I M n := rfl

section SectionImages

set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ : Sheaf J CommRingCat.{max u v}}

/-- Tensoring a section with the unit section of the structure module is
surjective onto the sheaf tensor. The pointwise tensor presheaf in this case
is already a sheaf, so its sheafification unit is an isomorphism. -/
theorem tensorSection_unit_surjective
    (M : ringedSiteModuleCategory.{u, v, max u v, max u v} J O₁) (U : Cᵒᵖ) :
    Function.Surjective (tensorSection O₁ (F := unitModule J O₁) (G := M) U (1 : O₁.obj.obj U)) := by
  let P := PresheafOfModules.Monoidal.tensorObj (unitModule J O₁).val M.val
  have hP : Presheaf.IsSheaf J P.presheaf := by
    exact (Presheaf.isSheaf_of_iso_iff (J := J)
      ((PresheafOfModules.toPresheaf (ringSheaf J O₁).obj).mapIso (λ_ M.val))).mpr M.isSheaf
  have hη : Function.Surjective ((moduleSheafificationUnitToVal O₁ P).app U).hom := by
    letI := isIso_toSheafify J hP
    exact (ConcreteCategory.bijective_of_isIso
      ((toSheafify J P.presheaf).app U)).surjective
  let e := ModuleSheafification.tensorObjIso O₁ (unitModule J O₁) M
  have he : Function.Surjective (e.inv.val.app U).hom :=
    ((SheafOfModules.evaluation (ringSheaf J O₁) U).mapIso e).symm.toLinearEquiv.surjective
  have hl : Function.Surjective ((λ_ M.val).inv.app U).hom :=
    ((PresheafOfModules.evaluation (ringSheaf J O₁).obj U).mapIso
      (λ_ M.val)).symm.toLinearEquiv.surjective
  intro x
  obtain ⟨z, hz⟩ := he x
  obtain ⟨t, ht⟩ := hη z
  obtain ⟨m, hm⟩ := hl t
  refine ⟨m, ?_⟩
  change e.inv.val.app U
    ((moduleSheafificationUnitToVal O₁ P).app U
      ((1 : O₁.obj.obj U) ⊗ₜ[O₁.obj.obj U] m)) = x
  change (1 : O₁.obj.obj U) ⊗ₜ[O₁.obj.obj U] m = t at hm
  rw [hm, ht, hz]

/-- The canonical structure-module action, evaluated on pure unit tensors,
is surjective. Its normalization on individual scalars is not needed for
ideal-power image comparisons. -/
theorem unitAction_tensorSection_surjective
    (M : ringedSiteModuleCategory.{u, v, max u v, max u v} J O₁) (U : Cᵒᵖ) :
    Function.Surjective (fun x : M.val.obj U ↦
      (((unitIsoTensorUnit (J := J) (𝒪 := O₁) ▷ᵢ M) ≪≫ λ_ M).hom.val.app U)
        (tensorSection O₁ U (1 : O₁.obj.obj U) x)) := by
  have h : Function.Surjective
      (((unitIsoTensorUnit (J := J) (𝒪 := O₁) ▷ᵢ M) ≪≫ λ_ M).hom.val.app U).hom :=
    ((SheafOfModules.evaluation (ringSheaf J O₁) U).mapIso
      ((unitIsoTensorUnit (J := J) (𝒪 := O₁) ▷ᵢ M) ≪≫ λ_ M)).toLinearEquiv.surjective
  exact h.comp (tensorSection_unit_surjective M U)

/-- Evaluation of the ideal action on a pure tensor first applies the
original subobject inclusion, then the canonical structure-module action. -/
theorem action_tensorSection
    (I : Subobject (unitModule J O₁))
    (M : ringedSiteModuleCategory.{u, v, max u v, max u v} J O₁) (U : Cᵒᵖ)
    (s : (I : ringedSiteModuleCategory J O₁).val.obj U) (x : M.val.obj U) :
    (action I M).val.app U (tensorSection O₁ U s x) =
      (((unitIsoTensorUnit (J := J) (𝒪 := O₁) ▷ᵢ M) ≪≫ λ_ M).hom.val.app U)
        (tensorSection O₁ U (SheafOfModules.Subobject.inclusionApp I U s) x) := by
  change (((unitIsoTensorUnit (J := J) (𝒪 := O₁) ▷ᵢ M) ≪≫ λ_ M).hom.val.app U)
    (((I.arrow ▷ M).val.app U) (tensorSection O₁ U s x)) = _
  congr 1
  simpa using tensorSection_naturality O₁ I.arrow (𝟙 M) U s x

/-- Ideal-power multiples of sections are in the sectionwise range of the
canonical tensor-power action. Only this inclusion is asserted: arbitrary
sheaf cokernels need not be right exact on sections. -/
theorem sections_pow_smul_le_range_powerAction
    (I : Subobject (unitModule J O₁))
    (M : ringedSiteModuleCategory.{u, v, max u v, max u v} J O₁) (U : Cᵒᵖ) (n : ℕ) :
    sections I U ^ n • (⊤ : Submodule (O₁.obj.obj U) (M.val.obj U)) ≤
      LinearMap.range ((powerAction I M n).val.app U).hom := by
  induction n with
  | zero =>
      intro x _
      refine ⟨(((unitIsoTensorUnit (J := J) (𝒪 := O₁) ▷ᵢ M) ≪≫ λ_ M).inv.val.app U) x, ?_⟩
      exact congrArg (fun f ↦ f.val.app U x)
        (((unitIsoTensorUnit (J := J) (𝒪 := O₁) ▷ᵢ M) ≪≫ λ_ M).inv_hom_id)
  | succ n ih =>
      rw [pow_succ', mul_smul]
      apply Submodule.smul_le.mpr
      intro r hr x hx
      let a : (tensorObj (unitModule J O₁) M).val.obj U →ₗ[O₁.obj.obj U] M.val.obj U := (((unitIsoTensorUnit (J := J) (𝒪 := O₁) ▷ᵢ M) ≪≫ λ_ M).hom.val.app U).hom
      let φ : M.val.obj U →ₗ[O₁.obj.obj U] M.val.obj U := a.comp (tensorSectionRight O₁ (F := unitModule J O₁) (G := M) U (1 : O₁.obj.obj U))
      have hφ : Function.Surjective φ := unitAction_tensorSection_surjective M U
      have hmap : (sections I U ^ n • (⊤ : Submodule (O₁.obj.obj U) (M.val.obj U))).map φ =
          sections I U ^ n • (⊤ : Submodule (O₁.obj.obj U) (M.val.obj U)) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hφ]
      rw [← hmap] at hx
      obtain ⟨y, hy, hφy⟩ := hx
      obtain ⟨s, hs⟩ := (mem_sections I U r).mp hr
      obtain ⟨t, ht⟩ := ih hy
      refine ⟨((α_ (I : ringedSiteModuleCategory J O₁)
        (TensorPower.sheaf O₁ (I : ringedSiteModuleCategory J O₁) n) M).inv.val.app U)
          (tensorSection O₁ U s t), ?_⟩
      change (action I M).val.app U
        (((I : ringedSiteModuleCategory J O₁) ◁ powerAction I M n).val.app U
          ((α_ (I : ringedSiteModuleCategory J O₁)
            (TensorPower.sheaf O₁ (I : ringedSiteModuleCategory J O₁) n) M).hom.val.app U
              (((α_ (I : ringedSiteModuleCategory J O₁)
                (TensorPower.sheaf O₁ (I : ringedSiteModuleCategory J O₁) n) M).inv.val.app U)
                  (tensorSection O₁ U s t)))) = r • x
      have ha := congrArg (fun f ↦ f.val.app U (tensorSection O₁ U s t))
        (α_ (I : ringedSiteModuleCategory J O₁)
          (TensorPower.sheaf O₁ (I : ringedSiteModuleCategory J O₁) n) M).inv_hom_id
      change ((α_ (I : ringedSiteModuleCategory J O₁)
        (TensorPower.sheaf O₁ (I : ringedSiteModuleCategory J O₁) n) M).hom.val.app U)
        (((α_ (I : ringedSiteModuleCategory J O₁)
        (TensorPower.sheaf O₁ (I : ringedSiteModuleCategory J O₁) n) M).inv.val.app U)
          (tensorSection O₁ U s t)) = tensorSection O₁ U s t at ha
      rw [ha]
      have hp : (((I : ringedSiteModuleCategory J O₁) ◁ powerAction I M n).val.app U)
          (tensorSection O₁ U s t) =
            tensorSection O₁ U s ((powerAction I M n).val.app U t) := by
        simpa using tensorSection_naturality O₁
          (𝟙 (I : ringedSiteModuleCategory J O₁)) (powerAction I M n) U s t
      rw [hp, ht, action_tensorSection, hs]
      have hscalar : tensorSection O₁ (F := unitModule J O₁) (G := M) U r y =
          r • tensorSection O₁ U (1 : O₁.obj.obj U) y := by
        simpa using congrArg (fun f ↦ f y)
          ((tensorSectionLinear O₁ (unitModule J O₁) M U).map_smul r (1 : O₁.obj.obj U))
      rw [hscalar, map_smul]
      exact congrArg (fun z ↦ r • z) hφy

end SectionImages

end SheafOfModules.RingedSite.IdealSheaf
