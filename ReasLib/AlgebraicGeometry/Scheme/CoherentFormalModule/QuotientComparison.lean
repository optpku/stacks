module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.RingTheory.AdicCompletion.InverseSystem
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections

/-!
# Affine limits and their stage projections

The section functor preserves inverse limits.  Restricting to the positive
stages gives a second limit cone, so the algebraic ideal-power kernel formula
transports to the actual module-sheaf limit and its canonical projections.
No statement about right exactness of sections is used here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open SheafOfModules.RingedSite SheafOfModules.RingedSite.IdealSheaf
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {X : Scheme.{u}} {I : X.IdealSheafData}

namespace LimitQuotient

/-- On an affine open, the kernel ideal subobject has the prescribed ideal
of sections. This uses the canonical closed-subscheme inclusion. -/
theorem ideal_sections_eq (I : X.IdealSheafData) (U : X.affineOpens) :
    sections I.toSubobject (op U.1) = I.ideal U := by
  exact (SheafOfModules.RingedSite.KernelIdeal.sections_eq_sectionIdeal.{u, u, u}
    (RingedSpace.Hom.commRingSheafPushforwardMap I.subschemeι.toShHom)
      (op U.1)).trans (I.ker_subschemeι_app U)

section ActionSections

universe v

open scoped TensorProduct

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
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

/-- Tensoring with a scalar in the structure module is scalar multiplication
of the tensor with its unit section. -/
theorem tensorSection_one_smul
    (M : ringedSiteModuleCategory.{u, v, max u v, max u v} J O₁) (U : Cᵒᵖ)
    (r : O₁.obj.obj U) (x : M.val.obj U) :
    tensorSection O₁ (F := unitModule J O₁) U r x =
      r • tensorSection O₁ U (1 : O₁.obj.obj U) x := by
  simpa using congrArg (fun f ↦ f x)
    ((tensorSectionLinear O₁ (unitModule J O₁) M U).map_smul r (1 : O₁.obj.obj U))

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

end ActionSections

/-- Positive indices, as ordinary inverse-system indices. -/
def positiveIndex : OrderDual ℕ+ ⥤ ℕᵒᵖ where
  obj i := op (OrderDual.ofDual i).val
  map {i j} f := (homOfLE (show (OrderDual.ofDual j).val ≤
    (OrderDual.ofDual i).val from leOfHom f)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Sections of all stages over a fixed affine open. -/
abbrev sectionsSystem (F : CoherentFormalModules X I) (U : X.affineOpens) :
    ℕᵒᵖ ⥤ ModuleCat Γ(X, U.1) :=
  moduleSystem F ⋙ SheafOfModules.evaluation X.ringCatSheaf (op U.1)

/-- The positive tail of the affine section system. -/
abbrev positiveSystem (F : CoherentFormalModules X I) (U : X.affineOpens) :
    PNatInverseSystem (ModuleCat Γ(X, U.1)) :=
  positiveIndex ⋙ sectionsSystem F U

/-- Transition surjectivity follows directly from the defining quotient bijection.
This is the only existence statement used by the recursive section construction. -/
theorem step_surjective (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    Function.Surjective (((F.obj.stepMap n).hom.val.app (op U.1)).hom) := by
  obtain ⟨h, hh⟩ := F.property.2 n U
  intro x
  obtain ⟨q, hq⟩ := hh.surjective x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨y, hq⟩

/-- The positive section system has surjective successor maps. -/
theorem positive_step_surjective (F : CoherentFormalModules X I) (U : X.affineOpens)
    (n : ℕ+) : Function.Surjective ((positiveSystem F U).stepLinearMap n) :=
  step_surjective F U n

/-- Recover the zeroth coordinate from the first positive coordinate. -/
def fullConeApp (F : CoherentFormalModules X I) (U : X.affineOpens) :
    ∀ n : ℕ, limit (positiveSystem F U) ⟶ (sectionsSystem F U).obj (op n)
  | 0 => limit.π (positiveSystem F U) (OrderDual.toDual 1) ≫
      SequentialInverseSystem.stepMap (sectionsSystem F U) 0
  | n + 1 => limit.π (positiveSystem F U) (OrderDual.toDual (Nat.succPNat n))

/-- Reinstating the zeroth coordinate gives a compatible cone. -/
theorem fullConeApp_naturality (F : CoherentFormalModules X I) (U : X.affineOpens)
    (n : ℕ) :
    fullConeApp F U (n + 1) ≫ SequentialInverseSystem.stepMap (sectionsSystem F U) n = fullConeApp F U n := by
  cases n with
  | zero => rfl
  | succ n =>
    exact limit.w (positiveSystem F U)
      (homOfLE (show OrderDual.toDual (Nat.succPNat (n + 1)) ≤
        OrderDual.toDual (Nat.succPNat n) from Nat.succPNat_mono (Nat.le_succ n)))

/-- The positive limit maps canonically to the full section limit. -/
def fullCone (F : CoherentFormalModules X I) (U : X.affineOpens) :
    Cone (sectionsSystem F U) where
  pt := limit (positiveSystem F U)
  π := NatTrans.ofOpSequence (fullConeApp F U)
    (fun n => (Category.id_comp _).trans (fullConeApp_naturality F U n).symm)

/-- Interpret a compatible affine family as a section of the limit sheaf. -/
def toLimitSections (F : CoherentFormalModules X I) (U : X.affineOpens) :
    limit (positiveSystem F U) ⟶ (limitModule F).val.obj (op U.1) :=
  limit.lift (sectionsSystem F U) (fullCone F U) ≫
    (preservesLimitIso (SheafOfModules.evaluation X.ringCatSheaf (op U.1))
      (moduleSystem F)).inv

/-- The kernel of a successor map is the ideal power specified by the formal
module condition. -/
theorem step_kernel (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    (((F.obj.stepMap n).hom.val.app (op U.1)).hom).ker =
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
        ((F.obj.obj (op (n + 1))).obj.val.obj (op U.1))) := by
  obtain ⟨h, hh⟩ := F.property.2 n U
  ext x
  constructor
  · intro hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply hh.injective
    simpa using hx
  · exact fun hx ↦ h hx

/-- The canonical cone on positive affine sections has the actual limit-sheaf
sections as its vertex. -/
def positiveCone (F : CoherentFormalModules X I) (U : X.affineOpens) :
    Cone (positiveSystem F U) :=
  (SheafOfModules.evaluation X.ringCatSheaf (op U.1)).mapCone
    ((limit.cone (moduleSystem F)).whisker positiveIndex)

/-- Extend a cone on the positive stages to all stages, using the next
positive coordinate for each ordinary coordinate. -/
def extendCone (F : CoherentFormalModules X I) (U : X.affineOpens)
    (s : Cone (positiveSystem F U)) : Cone (sectionsSystem F U) where
  pt := s.pt
  π :=
    { app i := s.π.app (OrderDual.toDual i.unop.succPNat) ≫
        (sectionsSystem F U).map (homOfLE i.unop.le_succ).op
      naturality := by
        intro i j f
        change (𝟙 s.pt) ≫ s.π.app (OrderDual.toDual j.unop.succPNat) ≫
          (sectionsSystem F U).map (homOfLE j.unop.le_succ).op =
          (s.π.app (OrderDual.toDual i.unop.succPNat) ≫
          (sectionsSystem F U).map (homOfLE i.unop.le_succ).op) ≫
            (sectionsSystem F U).map f
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
        have h : j.unop.succPNat ≤ i.unop.succPNat :=
          Nat.succPNat_mono (leOfHom f.unop)
        rw [← s.w (homOfLE h : OrderDual.toDual i.unop.succPNat ⟶
          OrderDual.toDual j.unop.succPNat), Category.assoc]
        change _ ≫ (sectionsSystem F U).map _ ≫ (sectionsSystem F U).map _ = _
        rw [← Functor.map_comp]
        rfl }

/-- Sections preserve the sheaf limit, and adjoining the zeroth coordinate
preserves the universal property of a positive-stage cone. -/
def positiveConeIsLimit (F : CoherentFormalModules X I) (U : X.affineOpens) :
    IsLimit (positiveCone F U) where
  lift s := (isLimitOfPreserves
    (SheafOfModules.evaluation X.ringCatSheaf (op U.1))
      (limit.isLimit (moduleSystem F))).lift (extendCone F U s)
  fac s j := by
    change _ ≫ (SheafOfModules.evaluation X.ringCatSheaf (op U.1)).map
      (stageProjection F j.ofDual.val) = s.π.app j
    rw (config := { transparency := .all }) [(isLimitOfPreserves
      (SheafOfModules.evaluation X.ringCatSheaf (op U.1))
        (limit.isLimit (moduleSystem F))).fac]
    exact s.w (homOfLE (show j.ofDual ≤ j.ofDual.val.succPNat from
      Nat.le_succ j.ofDual.val))
  uniq s m hm := by
    apply (isLimitOfPreserves
      (SheafOfModules.evaluation X.ringCatSheaf (op U.1))
        (limit.isLimit (moduleSystem F))).hom_ext
    intro i
    rw (config := { transparency := .all }) [(isLimitOfPreserves
      (SheafOfModules.evaluation X.ringCatSheaf (op U.1))
        (limit.isLimit (moduleSystem F))).fac]
    change m ≫ (SheafOfModules.evaluation X.ringCatSheaf (op U.1)).map
      (stageProjection F i.unop) = s.π.app _ ≫ _
    have hw := congrArg
      (fun k ↦ (SheafOfModules.evaluation X.ringCatSheaf (op U.1)).map k)
      (limit.w (moduleSystem F) (homOfLE i.unop.le_succ).op)
    rw [Functor.map_comp] at hw
    rw [← hw, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ (sectionsSystem F U).map
      (homOfLE i.unop.le_succ).op) (hm (OrderDual.toDual i.unop.succPNat))

/-- The canonical isomorphism between actual limit-sheaf sections and the
limit of the positive affine section system. -/
def positiveLimitIso (F : CoherentFormalModules X I) (U : X.affineOpens) :
    (limitModule F).val.obj (op U.1) ≅ limit (positiveSystem F U) :=
  (positiveConeIsLimit F U).conePointUniqueUpToIso (limit.isLimit _)

/-- The comparison of limits preserves each positive stage projection. -/
theorem positiveLimitIso_projection (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ+) :
    (positiveLimitIso F U).hom ≫
        limit.π (positiveSystem F U) (OrderDual.toDual n) =
      (stageProjection F n.val).val.app (op U.1) := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

/-- Each coordinate of `toLimitSections` is the corresponding cone leg. -/
theorem toLimitSections_projection (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) :
    toLimitSections F U ≫ (stageProjection F n).val.app (op U.1) =
      fullConeApp F U n := by
  dsimp only [toLimitSections]
  rw (config := { transparency := .all })
    [Category.assoc, preservesLimitIso_inv_π, limit.lift_π]
  rfl

/-- Linear maps carry ideal multiples into the same ideal multiple. -/
theorem map_mem_ideal_smul {R : Type u} [CommRing R]
    {L N : Type u} [AddCommGroup L] [Module R L]
    [AddCommGroup N] [Module R N] (J : Ideal R) (f : L →ₗ[R] N)
    {x : L} (hx : x ∈ J • (⊤ : Submodule R L)) :
    f x ∈ J • (⊤ : Submodule R N) := by
  exact Submodule.smul_induction_on hx (fun r hr y _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top) (fun x y hx hy ↦ by
    rw [map_add]
    exact Submodule.add_mem _ hx hy)

/-- The algebraic projection-kernel formula, transported to the actual
`limitModule` and `stageProjection`.  Only finite generation of the affine
ideal is needed for this transport. -/
theorem stageProjection_kernel_of_fg (F : CoherentFormalModules X I)
    (U : X.affineOpens) (hI : (I.ideal U).FG) (n : ℕ) :
    ((stageProjection F n).val.app (op U.1)).hom.ker =
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
        ((limitModule F).val.obj (op U.1))) := by
  apply le_antisymm
  · intro x hx
    by_cases hn : n = 0
    · subst n
      simp
    let p : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
    have hi := PNatInverseSystem.limitProjectionQuotient_bijective_of_successiveIdealPowerQuotients
      (positiveSystem F U) (I.ideal U) hI (positive_step_surjective F U)
      (fun k ↦ step_kernel F U k.val) p
    let e := (positiveLimitIso F U).toLinearEquiv
    have hx' : (positiveSystem F U).limitProjectionLinearMap p (e x) = 0 := by
      change ((positiveLimitIso F U).hom ≫
        limit.π (positiveSystem F U) (OrderDual.toDual p)).hom x = 0
      rw [positiveLimitIso_projection]
      exact hx
    have he : e x ∈ I.ideal U ^ n •
        (⊤ : Submodule Γ(X, U.1) (limit (positiveSystem F U) : ModuleCat Γ(X, U.1))) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      apply hi.injective
      simpa only [PNatInverseSystem.limitProjectionQuotient, Submodule.liftQ_apply,
        Submodule.mkQ_apply, map_zero] using hx'
    have he' := map_mem_ideal_smul (I.ideal U ^ n) e.symm.toLinearMap he
    change e.symm (e x) ∈ _ at he'
    simpa only [LinearEquiv.symm_apply_apply] using he'
  · apply Submodule.smul_le.mpr
    intro r hr x _
    change ((stageProjection F n).val.app (op U.1)).hom (r • x) = 0
    rw [map_smul]
    have hz : r • ((stageProjection F n).val.app (op U.1)).hom x ∈
        I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
          ((F.obj.obj (op n)).obj.val.obj (op U.1))) :=
      Submodule.smul_mem_smul hr Submodule.mem_top
    rw [F.property.1 n U] at hz
    exact hz

/-- On a Noetherian scheme all affine ideals are finitely generated, so the
kernel formula applies at every stage, including degree zero. -/
theorem stageProjection_kernel [IsNoetherian X] (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) :
    ((stageProjection F n).val.app (op U.1)).hom.ker =
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
        ((limitModule F).val.obj (op U.1))) := by
  letI : IsNoetherianRing Γ(X, U.1) :=
    IsLocallyNoetherian.component_noetherian U
  exact stageProjection_kernel_of_fg F U (IsNoetherian.noetherian _) n

/-- The actual sheaf quotient projection kills affine ideal-power multiples.
This uses the range of the tensor-power action, rather than assuming that
evaluation preserves cokernels. -/
theorem ideal_smul_le_ker_quotientProjection (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) :
    I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
        ((limitModule F).val.obj (op U.1))) ≤
      ((PowerQuotientModule.projection.{u, u, u} I.toSubobject
        (limitModule F) n).val.app (op U.1)).hom.ker := by
  intro x hx
  rw [← ideal_sections_eq I U] at hx
  obtain ⟨y, hy⟩ := sections_pow_smul_le_range_powerAction
    I.toSubobject (limitModule F) (op U.1) n hx
  rw [← hy]
  exact congrArg (fun f ↦ f.val.app (op U.1) y)
    (cokernel.condition (powerAction.{u, u, u} I.toSubobject (limitModule F) n))

/-- The comparison from the algebraic quotient of affine limit sections to
sections of the actual sheaf quotient. It is constructed by `liftQ`, without
assuming sectionwise right exactness. -/
def affineQuotientToSheafQuotient (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) :
    ((limitModule F).val.obj (op U.1) ⧸
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
        ((limitModule F).val.obj (op U.1)))) →ₗ[Γ(X, U.1)]
      (PowerQuotientModule.stage.{u, u, u} I.toSubobject
        (limitModule F) n).val.obj (op U.1) :=
  Submodule.liftQ _ ((PowerQuotientModule.projection.{u, u, u} I.toSubobject
    (limitModule F) n).val.app (op U.1)).hom (ideal_smul_le_ker_quotientProjection F U n)

/-- On a representative, the local quotient comparison is the canonical
sheaf quotient projection. -/
@[simp]
theorem affineQuotientToSheafQuotient_mk (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) (x : (limitModule F).val.obj (op U.1)) :
    affineQuotientToSheafQuotient F U n (Submodule.Quotient.mk x) =
      (PowerQuotientModule.projection.{u, u, u} I.toSubobject
        (limitModule F) n).val.app (op U.1) x := rfl

/-- Two lifts of the same stage section differ by an affine ideal-power
multiple, so their classes in the actual sheaf quotient coincide. -/
theorem quotientProjection_eq_of_stageProjection_eq [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ)
    (x y : (limitModule F).val.obj (op U.1))
    (h : (stageProjection F n).val.app (op U.1) x =
      (stageProjection F n).val.app (op U.1) y) :
    (PowerQuotientModule.projection.{u, u, u} I.toSubobject
        (limitModule F) n).val.app (op U.1) x =
      (PowerQuotientModule.projection.{u, u, u} I.toSubobject
        (limitModule F) n).val.app (op U.1) y := by
  have hd : x - y ∈ I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
      ((limitModule F).val.obj (op U.1))) := by
    rw [← stageProjection_kernel F U n, LinearMap.mem_ker, map_sub, h, sub_self]
  have hq := ideal_smul_le_ker_quotientProjection F U n hd
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hq
  exact hq

end LimitQuotient

end AlgebraicGeometry.Scheme.CoherentFormalModules
