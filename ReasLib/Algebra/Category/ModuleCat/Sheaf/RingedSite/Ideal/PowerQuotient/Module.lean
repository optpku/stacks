module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Multiplication
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Ideal-power quotients of module sheaves

The cokernels of the canonical ideal-power actions on a module sheaf form an inverse system.
This module also compares these cokernels with quotients by the actual multiplication-image
inclusions, and records induced maps, quotient universal properties, and inverse systems of
global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

/-- The quotient module sheaf `M / I ^ n M`, presented as the cokernel of the canonical action
of the `n`th tensor power of `I` on `M`. -/
noncomputable abbrev stage
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    ringedSiteModuleCategory.{u, v, w, w} J O :=
  cokernel (powerAction I M n)

/-- The canonical projection `M ⟶ M / I ^ n M`. -/
noncomputable abbrev projection
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    M ⟶ stage I M n :=
  cokernel.π (powerAction I M n)

/-- The quotient eliminator for a module map annihilating the power action. -/
noncomputable def desc
    (I : Subobject (unitModule J O))
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (n : ℕ)
    (f : M ⟶ N) (hf : powerAction I M n ≫ f = 0) : stage I M n ⟶ N :=
  cokernel.desc (powerAction I M n) f hf

@[reassoc, simp]
theorem projection_comp_desc
    (I : Subobject (unitModule J O))
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (n : ℕ)
    (f : M ⟶ N) (hf : powerAction I M n ≫ f = 0) :
    projection I M n ≫ desc I n f hf = f :=
  cokernel.π_desc _ _ _

/-- Uniqueness in the quotient universal property. -/
theorem desc_unique
    (I : Subobject (unitModule J O))
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (n : ℕ)
    (f : M ⟶ N) (hf : powerAction I M n ≫ f = 0)
    (g : stage I M n ⟶ N) (hg : projection I M n ≫ g = f) :
    g = desc I n f hf := by
  apply (cancel_epi (projection I M n)).1
  rw [hg, projection_comp_desc]

/-- A morphism of module sheaves induces a morphism between their quotients by `I ^ n`. -/
noncomputable def map
    (I : Subobject (unitModule J O))
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (f : M ⟶ N) (n : ℕ) :
    stage I M n ⟶ stage I N n :=
  cokernel.desc (powerAction I M n) (f ≫ projection I N n) (by
    have h := powerAction_naturality I n f
    change ((TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) ◁ f) ≫
        powerAction I N n = powerAction I M n ≫ f at h
    rw [← Category.assoc, ← h, Category.assoc, cokernel.condition, comp_zero])

/-- The quotient projection is natural in the module. -/
@[reassoc]
theorem projection_comp_map
    (I : Subobject (unitModule J O))
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (f : M ⟶ N) (n : ℕ) :
    projection I M n ≫ map I f n = f ≫ projection I N n := by
  apply cokernel.π_desc

/-- The canonical factor from the successor tensor-power action to the preceding action. -/
noncomputable def powerFactor
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    tensorObj
        (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) (n + 1)) M ⟶
      tensorObj
        (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M :=
  (α_ (I : ringedSiteModuleCategory J O)
      (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M).hom ≫
    action I (tensorObj
      (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M)

/-- The successor action factors through the preceding action. -/
@[reassoc]
theorem powerFactor_comp_powerAction
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    powerFactor I M n ≫ powerAction I M n = powerAction I M (n + 1) := by
  have h := action_naturality I (powerAction I M n)
  change ((I : ringedSiteModuleCategory J O) ◁ powerAction I M n) ≫ action I M =
    action I (tensorObj
      (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M) ≫
      powerAction I M n at h
  rw [powerAction_succ]
  dsimp only [powerFactor]
  simp only [Category.assoc]
  exact congrArg
    (fun k ↦ (α_ (I : ringedSiteModuleCategory J O)
      (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M).hom ≫ k)
    h.symm

/-- The transition `M / I ^ (n + 1) M ⟶ M / I ^ n M`. -/
noncomputable def step
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    stage I M (n + 1) ⟶ stage I M n :=
  cokernel.desc (powerAction I M (n + 1)) (projection I M n) (by
    rw [← powerFactor_comp_powerAction I M n]
    rw [Category.assoc, cokernel.condition, comp_zero])

/-- The successor quotient projection followed by the transition is the preceding quotient
projection. -/
@[reassoc]
theorem projection_comp_step
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    projection I M (n + 1) ≫ step I M n = projection I M n := by
  apply cokernel.π_desc

/-- The inverse system `n ↦ M / I ^ n M`. -/
noncomputable def system
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    ℕᵒᵖ ⥤ ringedSiteModuleCategory.{u, v, w, w} J O :=
  Functor.ofOpSequence (step I M)

/-- The inverse system `n ↦ H⁰(M / I ^ n M)` of global sections. -/
noncomputable def sectionsSystem
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) : ℕᵒᵖ ⥤ Type (max u w) :=
  system I M ⋙ SheafOfModules.sectionsFunctor (ringSheaf J O)

/-- Quotient maps commute with the successor transitions. -/
@[reassoc]
theorem map_step
    (I : Subobject (unitModule J O))
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (f : M ⟶ N) (n : ℕ) :
    map I f (n + 1) ≫ step I N n = step I M n ≫ map I f n := by
  apply (cancel_epi (projection I M (n + 1))).1
  simp only [projection_comp_map_assoc, projection_comp_step,
    projection_comp_step_assoc, projection_comp_map]

/-- The map of inverse systems induced by a module map. -/
noncomputable def systemMap
    (I : Subobject (unitModule J O))
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (f : M ⟶ N) :
    system I M ⟶ system I N :=
  NatTrans.ofOpSequence (F := system I M) (G := system I N) (fun n ↦ map I f n) (fun n ↦ by
    simpa only [system, Functor.ofOpSequence_map_homOfLE_succ] using (map_step I f n).symm)

/-- The quotient projections form a natural transformation from the constant system. -/
noncomputable def systemProjection
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    (Functor.const ℕᵒᵖ).obj M ⟶ system I M :=
  NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj M) (G := system I M)
    (fun n ↦ projection I M n) (fun n ↦ by
      change (𝟙 M) ≫ projection I M n = projection I M (n + 1) ≫
        (Functor.ofOpSequence (step I M)).map (homOfLE n.le_succ).op
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact (Category.id_comp _).trans (projection_comp_step I M n).symm)

/-- The quotient transition for any inequality of exponents. -/
noncomputable abbrev transition
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) {m n : ℕ} (h : n ≤ m) :
    stage I M m ⟶ stage I M n :=
  (system I M).map (homOfLE h).op

@[reassoc]
theorem projection_comp_transition
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) {m n : ℕ} (h : n ≤ m) :
    projection I M m ≫ transition I M h = projection I M n := by
  have hnat := (systemProjection I M).naturality (homOfLE h).op
  change (𝟙 M) ≫ projection I M n = projection I M m ≫ transition I M h at hnat
  exact hnat.symm.trans (Category.id_comp _)

@[simp]
theorem transition_refl
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    transition I M (le_refl n) = 𝟙 (stage I M n) :=
  (system I M).map_id (op n)

@[reassoc]
theorem transition_comp
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) {k m n : ℕ}
    (h : n ≤ m) (h' : m ≤ k) :
    transition I M h' ≫ transition I M h = transition I M (h.trans h') :=
  ((system I M).map_comp (homOfLE h').op (homOfLE h).op).symm

@[simp]
theorem transition_succ
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    transition I M n.le_succ = step I M n :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- Every inverse-system transition is linear on sections. -/
theorem transition_smul
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) {m n : ℕ} (h : n ≤ m)
    (U : Cᵒᵖ) (r : O.obj.obj U) (x : (stage I M m).val.obj U) :
    (transition I M h).val.app U (r • x) =
      r • (transition I M h).val.app U x :=
  ((transition I M h).val.app U).hom.map_smul r x

section MultiplicationImages

variable [HasSheafify J AddCommGrpCat.{w}]

/-- The multiplication image `I ^ n M`, as a sheaf subobject, not a sectionwise range. -/
noncomputable abbrev actionImage
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) : Subobject M :=
  imageSubobject (powerAction I M n)

/-- The canonical epimorphism onto the power multiplication image. -/
noncomputable abbrev actionImageFactor
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :=
  factorThruImageSubobject (powerAction I M n)

@[reassoc (attr := simp)]
theorem actionImageFactor_arrow
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    actionImageFactor I M n ≫ (actionImage I M n).arrow = powerAction I M n :=
  imageSubobject_arrow_comp _

/-- Multiplication by one more ideal factor decreases the multiplication image. -/
theorem actionImage_succ_le
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    actionImage I M (n + 1) ≤ actionImage I M n := by
  simpa only [powerFactor_comp_powerAction] using
    (imageSubobject_comp_le (powerFactor I M n) (powerAction I M n))

/-- The actual inclusion of successive multiplication images. -/
noncomputable def actionImageStep
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    (actionImage I M (n + 1) : ringedSiteModuleCategory J O) ⟶
      (actionImage I M n : ringedSiteModuleCategory J O) :=
  Subobject.ofLE _ _ (actionImage_succ_le I M n)

@[reassoc (attr := simp)]
theorem actionImageStep_arrow
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    actionImageStep I M n ≫ (actionImage I M n).arrow =
      (actionImage I M (n + 1)).arrow :=
  Subobject.ofLE_arrow _

/-- The tensor-power factor induces the specified inclusion of multiplication images. -/
@[reassoc]
theorem powerFactor_comp_actionImageFactor
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    powerFactor I M n ≫ actionImageFactor I M n =
      actionImageFactor I M (n + 1) ≫ actionImageStep I M n := by
  apply (cancel_mono (actionImage I M n).arrow).1
  simp [Category.assoc, powerFactor_comp_powerAction]

/-- The zeroth multiplication image is the entire module. -/
@[simp]
theorem actionImage_zero
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    actionImage I M 0 = ⊤ := by
  change imageSubobject
    (((unitIsoTensorUnit (J := J) (𝒪 := O) ▷ᵢ M) ≪≫ λ_ M).hom) = ⊤
  rw [imageSubobject_mono]
  exact Subobject.mk_eq_top_of_isIso _

/-- The successor image is obtained by multiplying the preceding image by `I`.
This is an equality of sheaf images; no exactness of sections is asserted. -/
theorem actionImage_succ
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    actionImage I M (n + 1) =
      imageSubobject (action I (actionImage I M n : ringedSiteModuleCategory J O) ≫
        (actionImage I M n).arrow) := by
  let e := (I : ringedSiteModuleCategory J O) ◁ actionImageFactor I M n
  haveI : Epi e := (inferInstance : Epi ((tensorLeft
    (I : ringedSiteModuleCategory J O)).map (actionImageFactor I M n)))
  have hFactor : (I : ringedSiteModuleCategory J O) ◁ powerAction I M n =
      e ≫ ((I : ringedSiteModuleCategory J O) ◁ (actionImage I M n).arrow) := by
    dsimp only [e]
    rw [← whiskerLeft_comp, actionImageFactor_arrow]
  have h : powerAction I M (n + 1) =
      (α_ (I : ringedSiteModuleCategory J O)
        (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M).hom ≫
      e ≫ action I (actionImage I M n : ringedSiteModuleCategory J O) ≫
        (actionImage I M n).arrow := by
    have hNat := action_naturality I (actionImage I M n).arrow
    change ((I : ringedSiteModuleCategory J O) ◁ (actionImage I M n).arrow) ≫
        action I M = action I (actionImage I M n : ringedSiteModuleCategory J O) ≫
          (actionImage I M n).arrow at hNat
    rw [powerAction_succ, hFactor, Category.assoc, hNat]
  have hImage := imageSubobject_iso_comp
    (α_ (I : ringedSiteModuleCategory J O)
      (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n) M).hom
    (e ≫ action I (actionImage I M n : ringedSiteModuleCategory J O) ≫
      (actionImage I M n).arrow)
  have hImage' : actionImage I M (n + 1) =
      imageSubobject (e ≫ action I (actionImage I M n : ringedSiteModuleCategory J O) ≫
        (actionImage I M n).arrow) := by
    simpa only [← h] using hImage
  rw [hImage']
  let g := action I (actionImage I M n : ringedSiteModuleCategory J O) ≫
    (actionImage I M n).arrow
  have hIso : IsIso (image.preComp e g) :=
    (isIso_iff_mono_and_epi _).mpr ⟨inferInstance, inferInstance⟩
  exact Subobject.mk_eq_mk_of_comm _ _ (@asIso _ _ _ _ (image.preComp e g) hIso)
    (image.preComp_ι e g)

/-- The successor multiplication image of the structure module is the product of the ideal
with the preceding multiplication image. -/
theorem actionImage_unit_succ_product
    (I : Subobject (unitModule J O)) (n : ℕ) :
    actionImage I (unitModule J O) (n + 1) =
      product I (actionImage I (unitModule J O) n) := by
  simpa only [product, productMap] using
    (actionImage_succ I (unitModule J O) n)

/-- The canonical transport of `productFactor` to the successor multiplication image.  The
transport is explicit because the two subobjects are identified by
`actionImage_unit_succ_product`. -/
noncomputable def actionImageProductFactor
    (I : Subobject (unitModule J O)) (n : ℕ) :
    tensorObj (I : ringedSiteModuleCategory J O)
        (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) ⟶
      (actionImage I (unitModule J O) (n + 1) : ringedSiteModuleCategory J O) :=
  productFactor I (actionImage I (unitModule J O) n) ≫
    eqToHom (congrArg (fun K : Subobject (unitModule J O) =>
      (K : ringedSiteModuleCategory J O))
      (actionImage_unit_succ_product I n).symm)

/-- The tensor-power source map into the product presentation of the successor image. -/
noncomputable def actionImageProductSource
    (I : Subobject (unitModule J O)) (n : ℕ) :
    tensorObj (tensorObj (I : ringedSiteModuleCategory J O)
        (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n))
        (unitModule J O) ⟶
      tensorObj (I : ringedSiteModuleCategory J O)
        (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) :=
  (α_ (I : ringedSiteModuleCategory J O)
      (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n)
      (unitModule J O)).hom ≫
    ((I : ringedSiteModuleCategory J O) ◁ actionImageFactor I (unitModule J O) n)

/-- The successor image factor transported to the left-recursive tensor-power source. -/
noncomputable def actionImageFactorSuccTransport
    (I : Subobject (unitModule J O)) (n : ℕ) :
    tensorObj (tensorObj (I : ringedSiteModuleCategory J O)
        (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n))
        (unitModule J O) ⟶
      (actionImage I (unitModule J O) (n + 1) : ringedSiteModuleCategory J O) :=
  eqToHom (congrArg (fun F : ringedSiteModuleCategory J O =>
      tensorObj F (unitModule J O))
      (TensorPower.sheaf_succ O (I : ringedSiteModuleCategory J O) n).symm) ≫
    actionImageFactor I (unitModule J O) (n + 1)

@[reassoc]
theorem actionImageProductSource_comp_actionImageProductFactor
    (I : Subobject (unitModule J O)) (n : ℕ) :
    actionImageProductSource I n ≫ actionImageProductFactor I n =
      actionImageFactorSuccTransport I n := by
  let h := actionImage_unit_succ_product I n
  have htransport :
      eqToHom (congrArg (fun K : Subobject (unitModule J O) =>
        (K : ringedSiteModuleCategory J O)) h.symm) ≫
          (actionImage I (unitModule J O) (n + 1)).arrow =
        (product I (actionImage I (unitModule J O) n)).arrow := by
    exact Subobject.arrow_congr _ _ h.symm
  apply (cancel_mono (actionImage I (unitModule J O) (n + 1)).arrow).1
  dsimp only [actionImageProductSource, actionImageProductFactor]
  simp only [Category.assoc]
  rw [htransport, productFactor_arrow]
  change
    (α_ (I : ringedSiteModuleCategory J O)
        (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n)
        (unitModule J O)).hom ≫
      ((I : ringedSiteModuleCategory J O) ◁
        actionImageFactor I (unitModule J O) n) ≫
        action I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) ≫
        (actionImage I (unitModule J O) n).arrow =
      eqToHom (congrArg (fun F : ringedSiteModuleCategory J O =>
        tensorObj F (unitModule J O))
        (TensorPower.sheaf_succ O (I : ringedSiteModuleCategory J O) n).symm) ≫
        actionImageFactor I (unitModule J O) (n + 1) ≫
          (actionImage I (unitModule J O) (n + 1)).arrow
  have hNat := action_naturality I (actionImageFactor I (unitModule J O) n)
  change
      ((I : ringedSiteModuleCategory J O) ◁
          actionImageFactor I (unitModule J O) n) ≫
        action I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) =
      action I (tensorObj (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n)
        (unitModule J O)) ≫ actionImageFactor I (unitModule J O) n at hNat
  rw [← Category.assoc
      ((I : ringedSiteModuleCategory J O) ◁ actionImageFactor I (unitModule J O) n)
      (action I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O))
      (actionImage I (unitModule J O) n).arrow, hNat]
  have hPowerNat := action_naturality I (powerAction I (unitModule J O) n)
  change
      ((I : ringedSiteModuleCategory J O) ◁ powerAction I (unitModule J O) n) ≫
        action I (unitModule J O) =
      action I (tensorObj (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n)
        (unitModule J O)) ≫ powerAction I (unitModule J O) n at hPowerNat
  rw [Category.assoc
      (action I (tensorObj (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n)
        (unitModule J O)))
      (actionImageFactor I (unitModule J O) n)
      (actionImage I (unitModule J O) n).arrow,
    actionImageFactor_arrow]
  rw [← hPowerNat]
  rw [actionImageFactor_arrow]
  rw [powerAction_succ]
  have hsheaf := TensorPower.sheaf_succ O (I : ringedSiteModuleCategory J O) n
  have htransportFull :
      eqToHom (congrArg (fun F : ringedSiteModuleCategory J O =>
        tensorObj F (unitModule J O)) hsheaf.symm) ≫
        ((α_ (I : ringedSiteModuleCategory J O)
            (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n)
            (unitModule J O)).hom ≫
          ((I : ringedSiteModuleCategory J O) ◁ powerAction I (unitModule J O) n) ≫
            action I (unitModule J O)) =
      (α_ (I : ringedSiteModuleCategory J O)
          (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) n)
          (unitModule J O)).hom ≫
        ((I : ringedSiteModuleCategory J O) ◁ powerAction I (unitModule J O) n) ≫
          action I (unitModule J O) := by
    cases hsheaf
    simp
  rw [htransportFull]

/-- The first power-action quotient of a multiplication image is canonically the quotient by
the corresponding product inclusion. -/
noncomputable def actionImageProductCokernelIso
    (I : Subobject (unitModule J O)) (n : ℕ) :
    stage I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) 1 ≅
      cokernel (productInclusionRight I (actionImage I (unitModule J O) n)) :=
  powerActionProductCokernelIso I (actionImage I (unitModule J O) n)

/-- The hom of `actionImageProductCokernelIso`, exposed as named quotient data. -/
noncomputable def actionImageProductCokernelHom
    (I : Subobject (unitModule J O)) (n : ℕ) :
    stage I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) 1 ⟶
      cokernel (productInclusionRight I (actionImage I (unitModule J O) n)) :=
  (actionImageProductCokernelIso I n).hom

/-- The inv of `actionImageProductCokernelIso`, exposed as named quotient data. -/
noncomputable def actionImageProductCokernelInv
    (I : Subobject (unitModule J O)) (n : ℕ) :
    cokernel (productInclusionRight I (actionImage I (unitModule J O) n)) ⟶
      stage I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) 1 :=
  (actionImageProductCokernelIso I n).inv

@[simp]
theorem actionImageProductCokernelHom_comp_inv
    (I : Subobject (unitModule J O)) (n : ℕ) :
    actionImageProductCokernelHom I n ≫ actionImageProductCokernelInv I n =
      𝟙 _ := by
  exact (actionImageProductCokernelIso I n).hom_inv_id

@[simp]
theorem actionImageProductCokernelInv_comp_hom
    (I : Subobject (unitModule J O)) (n : ℕ) :
    actionImageProductCokernelInv I n ≫ actionImageProductCokernelHom I n =
      𝟙 _ := by
  exact (actionImageProductCokernelIso I n).inv_hom_id

@[reassoc (attr := simp)]
theorem projection_comp_actionImageProductCokernelHom
    (I : Subobject (unitModule J O)) (n : ℕ) :
    projection I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) 1 ≫
        actionImageProductCokernelHom I n =
      cokernel.π (productInclusionRight I (actionImage I (unitModule J O) n)) := by
  simpa only [actionImageProductCokernelHom, actionImageProductCokernelIso] using
    (π_comp_powerActionProductCokernelIso_hom I
      (actionImage I (unitModule J O) n))

@[reassoc (attr := simp)]
theorem productCokernelProjection_comp_actionImageProductCokernelInv
    (I : Subobject (unitModule J O)) (n : ℕ) :
    cokernel.π (productInclusionRight I (actionImage I (unitModule J O) n)) ≫
        actionImageProductCokernelInv I n =
      projection I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) 1 := by
  simpa only [actionImageProductCokernelInv, actionImageProductCokernelIso] using
    (π_comp_powerActionProductCokernelIso_inv I
      (actionImage I (unitModule J O) n))

@[reassoc (attr := simp)]
theorem projection_comp_actionImageProductCokernelIso_hom
    (I : Subobject (unitModule J O)) (n : ℕ) :
    projection I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) 1 ≫
        (actionImageProductCokernelIso I n).hom =
      cokernel.π (productInclusionRight I (actionImage I (unitModule J O) n)) := by
  simpa only [actionImageProductCokernelIso] using
    (π_comp_powerActionProductCokernelIso_hom I
      (actionImage I (unitModule J O) n))

/-- The product inclusion transported to the successor multiplication image. -/
noncomputable def productInclusionRightOnActionImage
    (I : Subobject (unitModule J O)) (n : ℕ) :
    (actionImage I (unitModule J O) (n + 1) : ringedSiteModuleCategory J O) ⟶
      (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) :=
  eqToHom (congrArg (fun K : Subobject (unitModule J O) =>
      (K : ringedSiteModuleCategory J O))
      (actionImage_unit_succ_product I n)) ≫
    productInclusionRight I (actionImage I (unitModule J O) n)

@[reassoc]
theorem actionImageStep_eq_productInclusionRightOnActionImage
    (I : Subobject (unitModule J O)) (n : ℕ) :
    actionImageStep I (unitModule J O) n =
      productInclusionRightOnActionImage I n := by
  apply (cancel_mono (actionImage I (unitModule J O) n).arrow).1
  dsimp only [productInclusionRightOnActionImage]
  rw [actionImageStep_arrow, Category.assoc,
    productInclusionRight_comp_arrow]
  exact (Subobject.arrow_congr _ _ (actionImage_unit_succ_product I n)).symm

/-- The inclusion of the successor image, viewed through the product presentation. -/
noncomputable def actionImageProductStep
    (I : Subobject (unitModule J O)) (n : ℕ) :
    (product I (actionImage I (unitModule J O) n) : ringedSiteModuleCategory J O) ⟶
      (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) :=
  eqToHom (congrArg (fun K : Subobject (unitModule J O) =>
      (K : ringedSiteModuleCategory J O))
      (actionImage_unit_succ_product I n).symm) ≫
    actionImageStep I (unitModule J O) n

@[reassoc]
theorem actionImageProductStep_eq_productInclusionRight
    (I : Subobject (unitModule J O)) (n : ℕ) :
    actionImageProductStep I n =
      productInclusionRight I (actionImage I (unitModule J O) n) := by
  apply (cancel_mono (actionImage I (unitModule J O) n).arrow).1
  dsimp only [actionImageProductStep]
  rw [Category.assoc, actionImageStep_arrow,
    productInclusionRight_comp_arrow]
  exact Subobject.arrow_congr _ _ (actionImage_unit_succ_product I n).symm

/-- The quotient comparison for a successor image and the corresponding product quotient. -/
noncomputable def actionImageStepProductCokernelIso
    (I : Subobject (unitModule J O)) (n : ℕ) :
    cokernel (actionImageStep I (unitModule J O) n) ≅
      cokernel (productInclusionRight I (actionImage I (unitModule J O) n)) :=
  cokernelIsoOfEq (actionImageStep_eq_productInclusionRightOnActionImage I n) ≪≫
    cokernelEpiComp
      (eqToHom (congrArg (fun K : Subobject (unitModule J O) =>
        (K : ringedSiteModuleCategory J O))
        (actionImage_unit_succ_product I n)))
      (productInclusionRight I (actionImage I (unitModule J O) n))

@[reassoc (attr := simp)]
theorem imageStepProjection_comp_actionImageStepProductCokernelIso_hom
    (I : Subobject (unitModule J O)) (n : ℕ) :
    cokernel.π (actionImageStep I (unitModule J O) n) ≫
        (actionImageStepProductCokernelIso I n).hom =
      cokernel.π (productInclusionRight I (actionImage I (unitModule J O) n)) := by
  simp only [actionImageStepProductCokernelIso, Iso.trans_hom,
    π_comp_cokernelIsoOfEq_hom_assoc, cokernelEpiComp_hom]
  change
    cokernel.π (eqToHom (congrArg (fun K : Subobject (unitModule J O) =>
      (K : ringedSiteModuleCategory J O))
      (actionImage_unit_succ_product I n)) ≫
        productInclusionRight I (actionImage I (unitModule J O) n)) ≫
      cokernel.desc _ (cokernel.π (productInclusionRight I
        (actionImage I (unitModule J O) n))) _ = _
  apply cokernel.π_desc

@[reassoc (attr := simp)]
theorem productCokernelProjection_comp_actionImageStepProductCokernelIso_inv
    (I : Subobject (unitModule J O)) (n : ℕ) :
    cokernel.π (productInclusionRight I (actionImage I (unitModule J O) n)) ≫
        (actionImageStepProductCokernelIso I n).inv =
      cokernel.π (actionImageStep I (unitModule J O) n) := by
  rw [← imageStepProjection_comp_actionImageStepProductCokernelIso_hom I n,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The quotient of an image by its successor is the first power quotient of that image. -/
noncomputable def actionImageStepPowerActionIso
    (I : Subobject (unitModule J O)) (n : ℕ) :
    stage I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) 1 ≅
      cokernel (actionImageStep I (unitModule J O) n) :=
  actionImageProductCokernelIso I n ≪≫
    (actionImageStepProductCokernelIso I n).symm

@[reassoc (attr := simp)]
theorem projection_comp_actionImageStepPowerActionIso_hom
    (I : Subobject (unitModule J O)) (n : ℕ) :
    projection I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) 1 ≫
        (actionImageStepPowerActionIso I n).hom =
      cokernel.π (actionImageStep I (unitModule J O) n) := by
  rw [actionImageStepPowerActionIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, projection_comp_actionImageProductCokernelIso_hom,
    productCokernelProjection_comp_actionImageStepProductCokernelIso_inv]

@[reassoc (attr := simp)]
theorem imageStepProjection_comp_actionImageStepPowerActionIso_inv
    (I : Subobject (unitModule J O)) (n : ℕ) :
    cokernel.π (actionImageStep I (unitModule J O) n) ≫
        (actionImageStepPowerActionIso I n).inv =
      projection I (actionImage I (unitModule J O) n : ringedSiteModuleCategory J O) 1 := by
  rw [← projection_comp_actionImageStepPowerActionIso_hom I n,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The quotient by the actual multiplication-image inclusion. -/
noncomputable abbrev imageStage
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :=
  cokernel (actionImage I M n).arrow

noncomputable abbrev imageProjection
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    M ⟶ imageStage I M n :=
  cokernel.π (actionImage I M n).arrow

/-- Annihilating the power action is equivalent to annihilating its image inclusion. -/
theorem actionImage_annihilate_iff
    (I : Subobject (unitModule J O))
    {M N : ringedSiteModuleCategory.{u, v, w, w} J O} (n : ℕ) (f : M ⟶ N) :
    powerAction I M n ≫ f = 0 ↔ (actionImage I M n).arrow ≫ f = 0 := by
  constructor
  · exact imageSubobject_arrow_comp_eq_zero
  · intro h
    rw [← actionImageFactor_arrow I M n, Category.assoc, h, comp_zero]

/-- Comparison to the quotient by the multiplication image, using the cokernel eliminator. -/
noncomputable def toImageStage
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    stage I M n ⟶ imageStage I M n :=
  desc I n (imageProjection I M n)
    ((actionImage_annihilate_iff I n _).mpr (cokernel.condition _))

/-- The reverse comparison is also an explicit cokernel eliminator. -/
noncomputable def fromImageStage
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    imageStage I M n ⟶ stage I M n :=
  cokernel.desc (actionImage I M n).arrow (projection I M n)
    ((actionImage_annihilate_iff I n _).mp (cokernel.condition _))

@[reassoc (attr := simp)]
theorem projection_comp_toImageStage
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    projection I M n ≫ toImageStage I M n = imageProjection I M n :=
  projection_comp_desc _ _ _ _

@[reassoc (attr := simp)]
theorem imageProjection_comp_fromImageStage
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    imageProjection I M n ≫ fromImageStage I M n = projection I M n :=
  cokernel.π_desc _ _ _

/-- The two cokernel presentations are canonically isomorphic, with both maps explicit. -/
noncomputable def imageStageIso
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    stage I M n ≅ imageStage I M n where
  hom := toImageStage I M n
  inv := fromImageStage I M n
  hom_inv_id := by
    apply (cancel_epi (projection I M n)).1
    simp
  inv_hom_id := by
    apply (cancel_epi (imageProjection I M n)).1
    simp

/-- The transition induced by inclusion of the actual multiplication images. -/
noncomputable def imageStep
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    imageStage I M (n + 1) ⟶ imageStage I M n :=
  cokernel.desc (actionImage I M (n + 1)).arrow (imageProjection I M n) (by
    rw [← actionImageStep_arrow I M n, Category.assoc, cokernel.condition, comp_zero])

@[reassoc (attr := simp)]
theorem imageProjection_comp_imageStep
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    imageProjection I M (n + 1) ≫ imageStep I M n = imageProjection I M n :=
  cokernel.π_desc _ _ _

/-- The explicit comparison commutes with successor transitions. -/
@[reassoc]
theorem toImageStage_step
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) :
    toImageStage I M (n + 1) ≫ imageStep I M n =
      step I M n ≫ toImageStage I M n := by
  apply (cancel_epi (projection I M (n + 1))).1
  simp [projection_comp_step_assoc]

/-- The inverse system of quotients by multiplication images. -/
noncomputable def imageSystem
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    ℕᵒᵖ ⥤ ringedSiteModuleCategory.{u, v, w, w} J O :=
  Functor.ofOpSequence (imageStep I M)

/-- The stagewise explicit comparisons give an isomorphism of inverse systems. -/
noncomputable def imageSystemIso
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) :
    system I M ≅ imageSystem I M :=
  let comparison : system I M ⟶ imageSystem I M :=
    NatTrans.ofOpSequence (F := system I M) (G := imageSystem I M)
      (fun n ↦ toImageStage I M n) (fun n ↦ by
        simpa only [system, imageSystem, Functor.ofOpSequence_map_homOfLE_succ]
          using (toImageStage_step I M n).symm)
  NatIso.ofComponents (fun n ↦ imageStageIso I M n.unop) (fun f ↦ comparison.naturality f)

/-- The comparison commutes with transitions for every inequality of exponents. -/
@[reassoc]
theorem toImageStage_transition
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) {m n : ℕ} (h : n ≤ m) :
    toImageStage I M m ≫ (imageSystem I M).map (homOfLE h).op =
      transition I M h ≫ toImageStage I M n :=
  ((imageSystemIso I M).hom.naturality (homOfLE h).op).symm

/-- The structure-module multiplication-image comparison inherits arbitrary transition
compatibility from `imageSystemIso`. -/
@[reassoc]
theorem unitImage_toImageStage_transition
    (I : Subobject (unitModule J O)) {m n : ℕ} (h : n ≤ m) :
    toImageStage I (unitModule J O) m ≫
        (imageSystem I (unitModule J O)).map (homOfLE h).op =
      transition I (unitModule J O) h ≫
        toImageStage I (unitModule J O) n :=
  toImageStage_transition I (unitModule J O) h

/-- The comparison on sections is linear over the section ring. -/
theorem toImageStage_smul
    (I : Subobject (unitModule J O))
    (M : ringedSiteModuleCategory.{u, v, w, w} J O) (n : ℕ) (U : Cᵒᵖ)
    (r : O.obj.obj U) (x : (stage I M n).val.obj U) :
    (toImageStage I M n).val.app U (r • x) =
      r • (toImageStage I M n).val.app U x :=
  ((toImageStage I M n).val.app U).hom.map_smul r x

end MultiplicationImages

end SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule
