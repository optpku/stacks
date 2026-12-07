module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ConstantCompletion.Universe
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant.ScalarExtension
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
open CategoryTheory Opposite CategoryTheory.MonoidalCategory CategoryTheory.Limits
open SheafOfModules.RingedSite SheafOfModules.RingedSite.ExtendedCech
noncomputable section
universe u v w
namespace RingedSite.Hom.ModuleDerived.ConstantCompletion.Quotient
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable {Λ : Type w} [CommRing Λ]
abbrev constantRingSheaf (Λ : Type w) [CommRing Λ] := Universe.constantRingSheaf J Λ
abbrev constantRingUnit (Λ : Type w) [CommRing Λ] := Universe.constantRingUnit J Λ
def constantSectionValue (a : Λ) (U : Cᵒᵖ) : (constantRingSheaf J Λ).obj.obj U :=
  ((constantRingUnit J Λ).app U).hom a
abbrev constantSection (a : Λ) := Universe.constantSection (J := J) Λ a
variable [HasImages (ringedSiteModuleCategory.{u, v, w, w} J (constantRingSheaf J Λ))]
abbrev constantIdealSheaf (I : Ideal Λ) (G : I.FiniteGeneratingFamily) :=
  Universe.constantIdealSheaf (J := J) Λ I G
section ConstantQuotient

/-- The coefficient quotient `q_n`, applied to constant ring sheaves. -/
def constantQuotientRingMap (I : Ideal Λ) (n : ℕ) :
    constantRingSheaf J Λ ⟶ constantRingSheaf J (Λ ⧸ I ^ n) :=
  (constantSheaf J CommRingCat.{w}).map
    (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n)))

/-- The ring-sheaf map sends the constant section `a` to the constant section
of its specified quotient class `q_n(a)`. -/
theorem constantQuotientRingMap_constantSectionValue (I : Ideal Λ) (n : ℕ)
    (a : Λ) (U : Cᵒᵖ) :
    ((constantQuotientRingMap J I n).hom.app U).hom (constantSectionValue J a U) =
      constantSectionValue J (Ideal.Quotient.mk (I ^ n) a) U := by
  have h := congrArg (fun f : (Functor.const Cᵒᵖ).obj (CommRingCat.of Λ) ⟶
      (constantRingSheaf J (Λ ⧸ I ^ n)).obj ↦ (f.app U).hom a)
    (toSheafify_naturality J ((Functor.const Cᵒᵖ).map
      (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n)))))
  exact h.symm

/-- The coefficient transition is induced by `Λ / I^(n+1) → Λ / I^n`. -/
def constantQuotientRingStep (I : Ideal Λ) (n : ℕ) :
    constantRingSheaf J (Λ ⧸ I ^ (n + 1)) ⟶ constantRingSheaf J (Λ ⧸ I ^ n) :=
  (constantSheaf J CommRingCat.{w}).map
    (CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))))

@[reassoc]
theorem constantQuotientRingMap_step (I : Ideal Λ) (n : ℕ) :
    constantQuotientRingMap J I (n + 1) ≫ constantQuotientRingStep J I n =
      constantQuotientRingMap J I n := by
  rw [constantQuotientRingMap, constantQuotientRingStep, ← Functor.map_comp]
  congr 1

/-- The actual constant quotient coefficient module, restricted to `Λ̲`. -/
abbrev constantQuotientModule (I : Ideal Λ) (n : ℕ) :
    ringedSiteModuleCategory J (constantRingSheaf J Λ) :=
  (SheafOfModules.restrictScalars
    (ringSheafMap (constantQuotientRingMap J I n))).obj
      (unitModule J (constantRingSheaf J (Λ ⧸ I ^ n)))

/-- The actual quotient-ring transition, as a map of modules over `Λ̲`. -/
def constantQuotientModuleStep (I : Ideal Λ) (n : ℕ) :
    constantQuotientModule J I (n + 1) ⟶ constantQuotientModule J I n where
  val := PresheafOfModules.homMk
    (Functor.whiskerRight (ringSheafMap (constantQuotientRingStep J I n)).hom
      (forget₂ RingCat.{w} AddCommGrpCat.{w})) (fun U r x ↦ by
        let y : (constantRingSheaf J (Λ ⧸ I ^ (n + 1))).obj.obj U := x
        change ((constantQuotientRingStep J I n).hom.app U).hom
            (((constantQuotientRingMap J I (n + 1)).hom.app U).hom r * y) =
          ((constantQuotientRingMap J I n).hom.app U).hom r *
            ((constantQuotientRingStep J I n).hom.app U).hom y
        rw [map_mul]
        have h := congrArg (fun f : constantRingSheaf J Λ ⟶
            constantRingSheaf J (Λ ⧸ I ^ n) ↦ (f.hom.app U).hom r)
          (constantQuotientRingMap_step J I n)
        exact congrArg (fun a ↦ a * ((constantQuotientRingStep J I n).hom.app U).hom y) h)

/-- The module map induced by the quotient of coefficient rings. It sends the
unit section to the unit section and therefore sends `a` to `q_n(a)`. -/
def constantQuotientProjection (I : Ideal Λ) (n : ℕ) :
    unitModule J (constantRingSheaf J Λ) ⟶ constantQuotientModule J I n :=
  Universe.unitMapLifted (constantQuotientRingMap J I n)

/-- On every local section, the module projection is the coefficient ring map. -/
theorem constantQuotientProjection_app (I : Ideal Λ) (n : ℕ) (U : Cᵒᵖ)
    (r : (constantRingSheaf J Λ).obj.obj U) :
    ((constantQuotientProjection J I n).val.app U).hom r =
      ((constantQuotientRingMap J I n).hom.app U).hom r := by
  rfl

@[reassoc]
theorem constantQuotientProjection_step (I : Ideal Λ) (n : ℕ) :
    constantQuotientProjection J I (n + 1) ≫ constantQuotientModuleStep J I n =
      constantQuotientProjection J I n := by
  apply (constantQuotientModule J I n).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  change ((constantQuotientRingStep J I n).hom.app U).hom
    (((constantQuotientRingMap J I (n + 1)).hom.app U).hom 1) =
      ((constantQuotientRingMap J I n).hom.app U).hom 1
  simp only [map_one]

section QuotientAnnihilation

set_option backward.isDefEq.respectTransparency false

/-- The zeroth coefficient quotient is the zero module: the sheafification
unit is a unital map from the zero quotient ring on every object. -/
theorem constantQuotientProjection_zero (I : Ideal Λ) :
    constantQuotientProjection J I 0 = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  letI : Subsingleton (Λ ⧸ I ^ 0) :=
    Ideal.Quotient.subsingleton_iff.mpr (by simp)
  have h : (0 : (constantRingSheaf J (Λ ⧸ I ^ 0)).obj.obj U) = 1 := by
    calc
      _ = ((constantRingUnit J (Λ ⧸ I ^ 0)).app U).hom 0 := (map_zero _).symm
      _ = ((constantRingUnit J (Λ ⧸ I ^ 0)).app U).hom 1 :=
        congrArg _ (Subsingleton.elim (0 : Λ ⧸ I ^ 0) 1)
      _ = _ := map_one _
  letI : Subsingleton ((constantRingSheaf J (Λ ⧸ I ^ 0)).obj.obj U) :=
    subsingleton_of_zero_eq_one h
  change ((constantQuotientRingMap J I 0).hom.app U).hom r = 0
  exact Subsingleton.elim _ _

/-- At stage zero the coefficient projection annihilates the structure-module
power action, without using the admitted positive-power comparison. -/
theorem constantQuotientProjection_annihilates_zero (I : Ideal Λ) (G : I.FiniteGeneratingFamily) :
    IdealSheaf.powerAction (constantIdealSheaf J I G)
        (unitModule J (constantRingSheaf J Λ)) 0 ≫
      constantQuotientProjection J I 0 = 0 := by
  rw [IdealSheaf.powerAction_zero, constantQuotientProjection_zero, CategoryTheory.Limits.comp_zero]

/-- The first coefficient projection kills the inclusion of the generated
constant ideal; it suffices to check the actual free generators. -/
theorem constantIdealSheaf_arrow_comp_first_quotient (I : Ideal Λ) (G : I.FiniteGeneratingFamily) :
    (constantIdealSheaf J I G).arrow ≫ constantQuotientProjection J I 1 = 0 := by
  change (imageSubobject (Universe.familyMapAt
    (fun i : G.Index ↦ constantSection J (G.generator i))).hom).arrow ≫ _ = 0
  apply imageSubobject_arrow_comp_eq_zero
  change (unitModule J (constantRingSheaf J Λ)).freeHomEquiv.symm
    (fun i : ULift.{w} G.Index ↦ constantSection J (G.generator i.down)) ≫ _ = 0
  rw [SheafOfModules.freeHomEquiv_symm_comp]
  apply (constantQuotientModule J I 1).freeHomEquiv.injective
  simp only [Equiv.apply_symm_apply]
  funext i
  apply PresheafOfModules.sections_ext
  intro U
  simp only [SheafOfModules.freeHomEquiv]
  change ((constantQuotientProjection J I 1).val.app U).hom
    (constantSectionValue J (G.generator i.down) U) = 0
  rw [constantQuotientProjection_app, constantQuotientRingMap_constantSectionValue]
  have hg : Ideal.Quotient.mk (I ^ 1) (G.generator i.down) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [pow_one] using G.mem i.down)
  change ((constantRingUnit J (Λ ⧸ I ^ 1)).app U).hom
    (Ideal.Quotient.mk (I ^ 1) (G.generator i.down)) = 0
  rw [hg, map_zero]

private theorem structureModuleAction_eq_rightUnitor
    (O : Sheaf J CommRingCat.{w}) :
    ((unitIsoTensorUnit (J := J) (𝒪 := O)).hom ▷ unitModule J O) ≫
        (λ_ (unitModule J O)).hom =
      ((unitModule J O) ◁ (unitIsoTensorUnit (J := J) (𝒪 := O)).hom) ≫
        (ρ_ (unitModule J O)).hom := by
  apply (cancel_mono (unitIsoTensorUnit (J := J) (𝒪 := O)).hom).mp
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
    rightUnitor_naturality]

/-- The first tensor-power action is killed by the first quotient. -/
theorem constantQuotientProjection_annihilates_one (I : Ideal Λ) (G : I.FiniteGeneratingFamily) :
    IdealSheaf.powerAction (constantIdealSheaf J I G)
        (unitModule J (constantRingSheaf J Λ)) 1 ≫
      constantQuotientProjection J I 1 = 0 := by
  suffices h : IdealSheaf.action (constantIdealSheaf J I G)
      (unitModule J (constantRingSheaf J Λ)) ≫ constantQuotientProjection J I 1 = 0 by
    rw [show (1 : ℕ) = 0 + 1 from rfl, IdealSheaf.powerAction_succ]
    simp only [Category.assoc, h, comp_zero]
  simp only [IdealSheaf.action, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← Category.assoc (f := (unitIsoTensorUnit (J := J)
    (𝒪 := constantRingSheaf J Λ)).hom ▷ unitModule J (constantRingSheaf J Λ)),
    structureModuleAction_eq_rightUnitor]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc,
    constantIdealSheaf_arrow_comp_first_quotient]
  simp only [comp_zero]

end QuotientAnnihilation

/-- Remaining positive-power obligation: products of at least two constant
ideal factors vanish in the corresponding coefficient quotient. -/
theorem constantQuotientProjection_annihilates_higher (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    IdealSheaf.powerAction (constantIdealSheaf J I G)
        (unitModule J (constantRingSheaf J Λ)) (n + 2) ≫
      constantQuotientProjection J I (n + 2) = 0 := sorry

/-- The coefficient quotient annihilates the actual ideal-power action. The
zeroth and first powers use the explicit proofs above; higher powers use the
separately named remaining obligation. -/
theorem constantQuotientProjection_annihilates (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    IdealSheaf.powerAction (constantIdealSheaf J I G)
        (unitModule J (constantRingSheaf J Λ)) n ≫
      constantQuotientProjection J I n = 0 := by
  cases n with
  | zero => exact constantQuotientProjection_annihilates_zero J I G
  | succ n =>
      cases n with
      | zero => exact constantQuotientProjection_annihilates_one J I G
      | succ n => exact constantQuotientProjection_annihilates_higher J I G n

/-- The canonical map from the constant-ideal-power cokernel to the constant
quotient coefficient module, constructed by the cokernel universal property. -/
def constantQuotientModuleComparison (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    IdealSheaf.PowerQuotientModule.stage (constantIdealSheaf J I G)
        (unitModule J (constantRingSheaf J Λ)) n ⟶ constantQuotientModule J I n :=
  CategoryTheory.Limits.cokernel.desc
    (IdealSheaf.powerAction (constantIdealSheaf J I G)
      (unitModule J (constantRingSheaf J Λ)) n)
    (constantQuotientProjection J I n) (constantQuotientProjection_annihilates J I G n)

/-- Normalization on the actual ideal-power quotient projection. -/
@[reassoc]
theorem constantQuotientModuleComparison_projection (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    IdealSheaf.PowerQuotientModule.projection (constantIdealSheaf J I G)
        (unitModule J (constantRingSheaf J Λ)) n ≫
      constantQuotientModuleComparison J I G n = constantQuotientProjection J I n :=
  CategoryTheory.Limits.cokernel.π_desc _ _ _

/-- Compatibility with the actual successor map of quotient coefficient rings. -/
@[reassoc]
theorem constantQuotientModuleComparison_step (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    constantQuotientModuleComparison J I G (n + 1) ≫ constantQuotientModuleStep J I n =
      IdealSheaf.PowerQuotientModule.step (constantIdealSheaf J I G)
        (unitModule J (constantRingSheaf J Λ)) n ≫
          constantQuotientModuleComparison J I G n := by
  apply (cancel_epi (IdealSheaf.PowerQuotientModule.projection
    (constantIdealSheaf J I G) (unitModule J (constantRingSheaf J Λ)) (n + 1))).1
  simp only [constantQuotientModuleComparison_projection_assoc,
    constantQuotientProjection_step,
    IdealSheaf.PowerQuotientModule.projection_comp_step_assoc,
    constantQuotientModuleComparison_projection]

end ConstantQuotient


variable [UnivLE.{max u v, w}]
/-- Derived tensor with the actual constant quotient coefficient module. -/
abbrev constantQuotientTensorStage (I : Ideal Λ)
    (K : RingedSiteDerived J (constantRingSheaf J Λ)) (n : ℕ) :
    RingedSiteDerived J (constantRingSheaf J Λ) :=
  (derivedTensorLeft K).obj
    ((DerivedCategory.singleFunctor
      (ringedSiteModuleCategory J (constantRingSheaf J Λ)) (0 : ℤ)).obj
        (constantQuotientModule J I n))

/-- Derived tensor of the actual adjacent coefficient quotient map. -/
def constantQuotientTensorStep (I : Ideal Λ)
    (K : RingedSiteDerived J (constantRingSheaf J Λ)) (n : ℕ) :
    constantQuotientTensorStage J I K (n + 1) ⟶ constantQuotientTensorStage J I K n :=
  (derivedTensorLeft K).map
    ((DerivedCategory.singleFunctor
      (ringedSiteModuleCategory J (constantRingSheaf J Λ)) (0 : ℤ)).map
        (constantQuotientModuleStep J I n))

/-- The comparison at an ideal-power quotient induced by the actual quotient-module
map, for every unbounded derived object and every exponent, including zero. -/
def completionToConstantQuotientTensor (I : Ideal Λ) (G : I.FiniteGeneratingFamily)
    (K : RingedSiteDerived J (constantRingSheaf J Λ)) (n : ℕ) :
    Universe.completionQuotientStage (constantIdealSheaf J I G) K n ⟶
      constantQuotientTensorStage J I K n :=
  (derivedTensorLeft K).map
    ((DerivedCategory.singleFunctor
      (ringedSiteModuleCategory J (constantRingSheaf J Λ)) (0 : ℤ)).map
        (constantQuotientModuleComparison J I G n))

/-- Tensoring the quotient projection followed by the comparison is tensoring
the actual coefficient quotient map. -/
theorem completionToConstantQuotientTensor_projection (I : Ideal Λ) (G : I.FiniteGeneratingFamily)
    (K : RingedSiteDerived J (constantRingSheaf J Λ)) (n : ℕ) :
    (derivedTensorLeft K).map
        ((DerivedCategory.singleFunctor
          (ringedSiteModuleCategory J (constantRingSheaf J Λ)) (0 : ℤ)).map
            (IdealSheaf.PowerQuotientModule.projection (constantIdealSheaf J I G)
              (unitModule J (constantRingSheaf J Λ)) n)) ≫
      completionToConstantQuotientTensor J I G K n =
    (derivedTensorLeft K).map
      ((DerivedCategory.singleFunctor
        (ringedSiteModuleCategory J (constantRingSheaf J Λ)) (0 : ℤ)).map
          (constantQuotientProjection J I n)) := by
  rw [completionToConstantQuotientTensor, ← Functor.map_comp, ← Functor.map_comp,
    constantQuotientModuleComparison_projection]

/-- The comparison commutes with adjacent transitions, including the map to
stage zero. -/
theorem completionToConstantQuotientTensor_step (I : Ideal Λ) (G : I.FiniteGeneratingFamily)
    (K : RingedSiteDerived J (constantRingSheaf J Λ)) (n : ℕ) :
    completionToConstantQuotientTensor J I G K (n + 1) ≫
        constantQuotientTensorStep J I K n =
      Universe.completionQuotientStep (constantIdealSheaf J I G) K n ≫
        completionToConstantQuotientTensor J I G K n := by
  simp only [completionToConstantQuotientTensor, constantQuotientTensorStep,
    Universe.completionQuotientStep, ← Functor.map_comp, constantQuotientModuleComparison_step]


end RingedSite.Hom.ModuleDerived.ConstantCompletion.Quotient

namespace RingedSite.Hom.ModuleDerived.ConstantCompletion.Quotient.Lifted

universe z
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {Λ : Type w} [CommRing Λ]
variable [J.HasSheafCompose (forget₂ CommRingCat.{max w z} RingCat.{max w z})]
variable [J.HasSheafCompose (forget₂ RingCat.{max w z} AddCommGrpCat.{max w z})]
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable [HasWeakSheafify J CommRingCat.{max w z}]
variable [J.WEqualsLocallyBijective CommRingCat.{max w z}]

/-- Lift first, so these constructions do not require sheafification of small rings. -/
abbrev coefficientRing := Universe.liftedConstantRing.{u, v, w, z} (J := J) Λ

abbrev coefficientIdeal (I : Ideal Λ) := Universe.liftedCoefficientIdeal.{w, z} I

/-- The lifted quotient is the original quotient transported by `ULift.up`.
Both directions are quotient maps, not inverses selected from an existence proof. -/
def quotientEquiv (I : Ideal Λ) (n : ℕ) :
    (Λ ⧸ I ^ n) ≃+* (ULift.{z} Λ ⧸ coefficientIdeal.{w, z} I ^ n) :=
  Ideal.quotientEquiv (I ^ n) (coefficientIdeal.{w, z} I ^ n)
    (ULift.ringEquiv : ULift.{z} Λ ≃+* Λ).symm (by
      rw [Ideal.map_pow]
      rfl)

theorem quotientEquiv_mk (I : Ideal Λ) (n : ℕ) (r : Λ) :
    quotientEquiv.{w, z} I n (Ideal.Quotient.mk (I ^ n) r) =
      Ideal.Quotient.mk (coefficientIdeal.{w, z} I ^ n) (ULift.up r) := rfl

theorem quotientEquiv_step (I : Ideal Λ) (n : ℕ) (x : Λ ⧸ I ^ (n + 1)) :
    Ideal.Quotient.factor (S := coefficientIdeal.{w, z} I ^ (n + 1))
        (T := coefficientIdeal.{w, z} I ^ n) (Ideal.pow_le_pow_right (Nat.le_succ n))
        (quotientEquiv.{w, z} I (n + 1) x) =
      quotientEquiv.{w, z} I n
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The original coefficient ring acts through `a ↦ ULift.up a` and the
constant-ring sheafification unit. -/
def coefficientAction (U : Cᵒᵖ) : Λ →+* (coefficientRing.{u, v, w, z} J (Λ := Λ)).obj.obj U :=
  ((Universe.constantRingUnit J (ULift.{z} Λ)).app U).hom.comp
    (ULift.ringEquiv : ULift.{z} Λ ≃+* Λ).symm.toRingHom

theorem coefficientAction_naturality {U V : Cᵒᵖ} (f : U ⟶ V) (r : Λ) :
    ((coefficientRing.{u, v, w, z} J (Λ := Λ)).obj.map f).hom
        (coefficientAction J U r) = coefficientAction J V r := by
  exact congrArg (fun k : CommRingCat.of (ULift.{z} Λ) ⟶
      (coefficientRing.{u, v, w, z} J (Λ := Λ)).obj.obj V ↦ k.hom (ULift.up r))
    ((Universe.constantRingUnit J (ULift.{z} Λ)).naturality f).symm

/-- Return to sheaves of modules over the original ring without changing carriers.
In particular this does not assert `UnivLE` from the pro-étale site to `w`. -/
def returnFunctor :
    ringedSiteModuleCategory.{u, v, max w z, max w z} J
        (coefficientRing.{u, v, w, z} J (Λ := Λ)) ⥤
      Sheaf J (_root_.ModuleCat.{max w z} Λ) :=
  CategoryTheory.Sheaf.ConstantModule.ScalarExtension.coefficientSheafFunctor
    (coefficientAction.{u, v, w, z} J) (coefficientAction_naturality J)

theorem returnFunctor_map_apply
    {M N : ringedSiteModuleCategory.{u, v, max w z, max w z} J
      (coefficientRing.{u, v, w, z} J (Λ := Λ))}
    (f : M ⟶ N) (U : Cᵒᵖ) (m : M.val.obj U) :
    (((returnFunctor.{u, v, w, z} J).map f).hom.app U) m = f.val.app U m := rfl

section ConstantModuleTransport

variable [J.HasSheafCompose (forget₂ (_root_.ModuleCat.{max w z} Λ) AddCommGrpCat.{max w z})]

/-- Change the constant coefficient action by `ULift.down`, retaining carriers. -/
def liftCoefficients :
    Sheaf J (_root_.ModuleCat.{max w z} Λ) ⥤ Sheaf J (_root_.ModuleCat.{max w z} (ULift.{z} Λ)) where
  obj F := ⟨F.obj ⋙ _root_.ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{z} Λ ≃+* Λ).toRingHom,
    Presheaf.isSheaf_of_isSheaf_comp J _
      (forget₂ (_root_.ModuleCat.{max w z} (ULift.{z} Λ)) AddCommGrpCat.{max w z})
      ((sheafCompose J
        (forget₂ (_root_.ModuleCat.{max w z} Λ) AddCommGrpCat.{max w z})).obj F).property⟩
  map f := ⟨Functor.whiskerRight f.hom (_root_.ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{z} Λ ≃+* Λ).toRingHom)⟩
  map_id F := by ext U m; rfl
  map_comp f g := by ext U m; rfl

/-- The specified constant-ring unit, viewed as a map of ring presheaves. -/
abbrev ringUnit :
    (Functor.const Cᵒᵖ).obj (RingCat.of (ULift.{z} Λ)) ⟶
      (ringSheaf J (coefficientRing.{u, v, w, z} J (Λ := Λ))).obj :=
  Functor.whiskerRight (Universe.constantRingUnit J (ULift.{z} Λ))
    (forget₂ CommRingCat.{max w z} RingCat.{max w z})

local instance : Presheaf.IsLocallyInjective J (ringUnit.{u, v, w, z} J (Λ := Λ)) := by
  letI : Presheaf.IsLocallyInjective J (Universe.constantRingUnit J (ULift.{z} Λ)) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J
      (toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of (ULift.{z} Λ)))))
  exact ⟨fun x y h ↦
    Presheaf.equalizerSieve_mem J (Universe.constantRingUnit J (ULift.{z} Λ)) x y h⟩

local instance : Presheaf.IsLocallySurjective J (ringUnit.{u, v, w, z} J (Λ := Λ)) := by
  letI : Presheaf.IsLocallySurjective J (Universe.constantRingUnit J (ULift.{z} Λ)) :=
    inferInstanceAs (Presheaf.IsLocallySurjective J
      (toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of (ULift.{z} Λ)))))
  exact ⟨fun s ↦ Presheaf.imageSieve_mem J (Universe.constantRingUnit J (ULift.{z} Λ)) s⟩

/-- The constant-module construction in the commutative-ring presentation.
It uses the existing constant-module presheaf functor and the specified
constant-ring unit, with no small-universe sheafification. -/
def constantModuleFunctor :
    Sheaf J (_root_.ModuleCat.{max w z} Λ) ⥤
      ringedSiteModuleCategory.{u, v, max w z, max w z} J
        (coefficientRing.{u, v, w, z} J (Λ := Λ)) :=
  liftCoefficients.{u, v, w, z} J ⋙
    CategoryTheory.Sheaf.ConstantModule.presheafFunctor ⋙
      PresheafOfModules.sheafification (ringUnit.{u, v, w, z} J)

/-- The constant-module unit, returned to the original coefficient category.
Its functions are exactly the module-sheafification generators. -/
def constantModuleUnit (F : Sheaf J (_root_.ModuleCat.{max w z} Λ)) :
    F ⟶ (returnFunctor.{u, v, w, z} J).obj
      ((constantModuleFunctor.{u, v, w, z} J).obj F) := by
  let η := (PresheafOfModules.sheafificationAdjunction
    (ringUnit.{u, v, w, z} J)).unit.app
      (CategoryTheory.Sheaf.ConstantModule.presheaf ((liftCoefficients.{u, v, w, z} J).obj F))
  exact { hom :=
    { app U := _root_.ModuleCat.ofHom (X := F.obj.obj U)
        (Y := ((returnFunctor.{u, v, w, z} J).obj
          ((constantModuleFunctor.{u, v, w, z} J).obj F)).obj.obj U)
        { toFun := η.app U
          map_add' := (η.app U).hom.map_add
          map_smul' := fun r m ↦ (η.app U).hom.map_smul (ULift.up r) m }
      naturality := fun _ _ f ↦ by
        ext m
        exact PresheafOfModules.naturality_apply η f m } }

theorem constantModuleUnit_naturality
    {F G : Sheaf J (_root_.ModuleCat.{max w z} Λ)} (f : F ⟶ G) :
    f ≫ constantModuleUnit.{u, v, w, z} J G =
      constantModuleUnit.{u, v, w, z} J F ≫
        (returnFunctor.{u, v, w, z} J).map
          ((constantModuleFunctor.{u, v, w, z} J).map f) := by
  ext U m
  exact congrArg (fun k ↦ k.app U m)
    ((PresheafOfModules.sheafificationAdjunction (ringUnit.{u, v, w, z} J)).unit.naturality
      (CategoryTheory.Sheaf.ConstantModule.presheafMap
        ((liftCoefficients.{u, v, w, z} J).map f)))

/-- Returning the constant-module construction recovers the original sheaf.
The underlying map is the sheafification unit of an already additive sheaf. -/
theorem constantModuleUnit_isIso (F : Sheaf J (_root_.ModuleCat.{max w z} Λ)) :
    IsIso (constantModuleUnit.{u, v, w, z} J F) := by
  let V := sheafToPresheaf J (_root_.ModuleCat.{max w z} Λ) ⋙
    (Functor.whiskeringRight Cᵒᵖ (_root_.ModuleCat.{max w z} Λ) AddCommGrpCat.{max w z}).obj
      (forget₂ (_root_.ModuleCat.{max w z} Λ) AddCommGrpCat.{max w z})
  haveI : IsIso (V.map (constantModuleUnit.{u, v, w, z} J F)) := by
    change IsIso (toSheafify J
      (F.obj ⋙ forget₂ (_root_.ModuleCat.{max w z} Λ) AddCommGrpCat.{max w z}))
    exact isIso_toSheafify J
      ((sheafCompose J (forget₂ (_root_.ModuleCat.{max w z} Λ) AddCommGrpCat.{max w z})).obj F).property
  exact isIso_of_reflects_iso (constantModuleUnit.{u, v, w, z} J F) V

/-- The inverse is uniquely determined by the specified, proved invertible unit. -/
def constantModuleUnitIso (F : Sheaf J (_root_.ModuleCat.{max w z} Λ)) :
    F ≅ (returnFunctor.{u, v, w, z} J).obj
      ((constantModuleFunctor.{u, v, w, z} J).obj F) := by
  letI := constantModuleUnit_isIso.{u, v, w, z} J F
  exact asIso (constantModuleUnit.{u, v, w, z} J F)

end ConstantModuleTransport

/-- The constant quotient in the actual lifted coefficient universe. -/
abbrev quotientModule (I : Ideal Λ) (n : ℕ) :=
  constantQuotientModule J (coefficientIdeal.{w, z} I) n

def quotientProjection (I : Ideal Λ) (n : ℕ) :
    unitModule J (coefficientRing.{u, v, w, z} J (Λ := Λ)) ⟶
      quotientModule.{u, v, w, z} J I n :=
  constantQuotientProjection J (coefficientIdeal.{w, z} I) n

variable [HasImages (ringedSiteModuleCategory.{u, v, max w z, max w z} J
  (coefficientRing.{u, v, w, z} J (Λ := Λ)))]

/-- On original constants the projection is the original quotient map,
followed by the explicit quotient transport. -/
theorem quotientProjection_constant (I : Ideal Λ) (n : ℕ) (r : Λ) (U : Cᵒᵖ) :
    ((quotientProjection.{u, v, w, z} J I n).val.app U).hom
        (coefficientAction.{u, v, w, z} J U r) =
      ((Universe.constantRingUnit J (ULift.{z} Λ ⧸ coefficientIdeal.{w, z} I ^ n)).app U).hom
        (quotientEquiv.{w, z} I n (Ideal.Quotient.mk (I ^ n) r)) :=
  constantQuotientRingMap_constantSectionValue J (coefficientIdeal.{w, z} I) n (ULift.up r) U

def quotientStep (I : Ideal Λ) (n : ℕ) :
    quotientModule.{u, v, w, z} J I (n + 1) ⟶ quotientModule.{u, v, w, z} J I n :=
  constantQuotientModuleStep J (coefficientIdeal.{w, z} I) n

abbrev idealSheaf (I : Ideal Λ) (G : I.FiniteGeneratingFamily) :=
  Universe.constantLiftedIdeal.{u, v, w, z} (J := J) Λ I G

abbrev stage (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :=
  IdealSheaf.PowerQuotientModule.stage (idealSheaf.{u, v, w, z} J I G)
    (unitModule J (coefficientRing.{u, v, w, z} J (Λ := Λ))) n

/-- The existing cokernel comparison applied to the explicitly lifted generators. -/
def comparison (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    stage.{u, v, w, z} J I G n ⟶ quotientModule.{u, v, w, z} J I n :=
  constantQuotientModuleComparison J (coefficientIdeal.{w, z} I)
    (Universe.liftedGeneratingFamily.{w, z} I G) n

@[reassoc]
theorem comparison_projection (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    IdealSheaf.PowerQuotientModule.projection (idealSheaf.{u, v, w, z} J I G)
        (unitModule J (coefficientRing.{u, v, w, z} J (Λ := Λ))) n ≫
      comparison.{u, v, w, z} J I G n = quotientProjection.{u, v, w, z} J I n :=
  constantQuotientModuleComparison_projection J (coefficientIdeal.{w, z} I)
    (Universe.liftedGeneratingFamily.{w, z} I G) n

@[reassoc]
theorem comparison_step (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    comparison.{u, v, w, z} J I G (n + 1) ≫ quotientStep.{u, v, w, z} J I n =
      IdealSheaf.PowerQuotientModule.step (idealSheaf.{u, v, w, z} J I G)
        (unitModule J (coefficientRing.{u, v, w, z} J (Λ := Λ))) n ≫
          comparison.{u, v, w, z} J I G n :=
  constantQuotientModuleComparison_step J (coefficientIdeal.{w, z} I)
    (Universe.liftedGeneratingFamily.{w, z} I G) n

/-- Return the specified comparison to the original constant coefficient category. -/
def returnedComparison (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    (returnFunctor.{u, v, w, z} J).obj (stage.{u, v, w, z} J I G n) ⟶
      (returnFunctor.{u, v, w, z} J).obj (quotientModule.{u, v, w, z} J I n) :=
  (returnFunctor.{u, v, w, z} J).map (comparison.{u, v, w, z} J I G n)

theorem returnedComparison_projection (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    (returnFunctor.{u, v, w, z} J).map
        (IdealSheaf.PowerQuotientModule.projection (idealSheaf.{u, v, w, z} J I G)
          (unitModule J (coefficientRing.{u, v, w, z} J (Λ := Λ))) n) ≫
      returnedComparison.{u, v, w, z} J I G n =
        (returnFunctor.{u, v, w, z} J).map (quotientProjection.{u, v, w, z} J I n) := by
  rw [returnedComparison, ← Functor.map_comp, comparison_projection]

theorem returnedComparison_step (I : Ideal Λ) (G : I.FiniteGeneratingFamily) (n : ℕ) :
    returnedComparison.{u, v, w, z} J I G (n + 1) ≫
        (returnFunctor.{u, v, w, z} J).map (quotientStep.{u, v, w, z} J I n) =
      (returnFunctor.{u, v, w, z} J).map
          (IdealSheaf.PowerQuotientModule.step (idealSheaf.{u, v, w, z} J I G)
            (unitModule J (coefficientRing.{u, v, w, z} J (Λ := Λ))) n) ≫
        returnedComparison.{u, v, w, z} J I G n := by
  simp only [returnedComparison, ← Functor.map_comp, comparison_step]

end RingedSite.Hom.ModuleDerived.ConstantCompletion.Quotient.Lifted
