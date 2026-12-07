module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealPower.AffineComparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Connecting
import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.IdealSheafOperations
import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.IdealSheafData
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Ideal-power quotient cohomology over an affine base

This module constructs the inverse system `H^p(X, F / I^n F)` and proves
kernel control, the Mittag-Leffler condition, and uniform image stabilization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.IdealPowerCohomology.Quotient

variable {A : Type u} [CommRing A]
variable {X : Scheme.{u}}
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

/-- The sheaf `F / I^n F` obtained from the pullback of `I` along `f`. -/
noncomputable abbrev stage (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) : X.Modules :=
  fromRingedSpaceObj X
    (PowerQuotientModule.stage.{u, u, u}
      ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject
      (toRingedSpaceObj X F) n)

/-- Stage `n` is the canonical ideal-power quotient of `F`. -/
theorem stage_eq (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) :
    stage I f F n =
      fromRingedSpaceObj X
        (PowerQuotientModule.stage.{u, u, u}
          ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject
          (toRingedSpaceObj X F) n) := rfl

/-- The canonical projection `F ⟶ F / I^n F`. -/
noncomputable abbrev projection (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) : F ⟶ stage I f F n :=
  fromRingedSpaceMap X
    (PowerQuotientModule.projection.{u, u, u}
      ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject
      (toRingedSpaceObj X F) n)

/-- The named projection is the canonical cokernel projection of the ideal-power action. -/
theorem projection_eq (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) :
    projection I f F n =
      fromRingedSpaceMap X
        (PowerQuotientModule.projection.{u, u, u}
          ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject
          (toRingedSpaceObj X F) n) := rfl

/-- The successor transition `F / I^(n+1) F ⟶ F / I^n F`. -/
noncomputable abbrev step (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) : stage I f F (n + 1) ⟶ stage I f F n :=
  fromRingedSpaceMap X
    (PowerQuotientModule.step.{u, u, u}
      ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject
      (toRingedSpaceObj X F) n)

/-- The named successor is the canonical quotient transition. -/
theorem step_eq (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) :
    step I f F n =
      fromRingedSpaceMap X
        (PowerQuotientModule.step.{u, u, u}
          ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject
          (toRingedSpaceObj X F) n) := rfl

/-- The inverse system `n ↦ F / I^n F` of module sheaves. -/
noncomputable def system (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) : SequentialInverseSystem X.Modules :=
  Functor.ofOpSequence (step I f F)

/-- The sheaf-level inverse system evaluates to the named quotient stage. -/
theorem system_obj (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) :
    (system I f F).obj (op n) = stage I f F n := rfl

/-- The cohomology object `H^p(X, F / I^n F)` as an `A`-module. -/
noncomputable abbrev cohomology (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p n : ℕ) : ModuleCat A :=
  Hom.cohomology f (stage I f F n) p

/-- Quotient cohomology is affine-base cohomology of the corresponding stage. -/
theorem cohomology_eq (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p n : ℕ) :
    cohomology I f F p n = Hom.cohomology f (stage I f F n) p := rfl

/-- The successor map on `H^p(X, F / I^n F)`. -/
noncomputable def cohomologyStep (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p n : ℕ) :
    cohomology I f F p (n + 1) ⟶ cohomology I f F p n :=
  (Hom.cohomologyFunctor f p).map (step I f F n)

/-- The named successor cohomology map is cohomology of the sheaf-level successor. -/
theorem cohomologyStep_eq (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p n : ℕ) :
    cohomologyStep I f F p n = (Hom.cohomologyFunctor f p).map (step I f F n) := rfl

/-- The inverse system `n ↦ H^p(X, F / I^n F)`. -/
noncomputable def tower (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p : ℕ) : SequentialInverseSystem (ModuleCat A) :=
  system I f F ⋙ Hom.cohomologyFunctor f p

/-- The object at index `n` of the quotient cohomology tower. -/
theorem tower_obj (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p n : ℕ) :
    (tower I f F p).obj (op n) = cohomology I f F p n := rfl

/-- Every successor transition of the quotient cohomology tower is `cohomologyStep`. -/
theorem tower_stepMap (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p n : ℕ) :
    (tower I f F p).stepMap n = cohomologyStep I f F p n := by
  change (Hom.cohomologyFunctor f p).map
      ((Functor.ofOpSequence (step I f F)).map
        (homOfLE (Nat.le_add_right n 1)).op) = _
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  rfl

/-- The canonical transition `H^p(X, F / I^k F) ⟶ H^p(X, F / I^n F)` for `n ≤ k`. -/
noncomputable def transition (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p : ℕ) {n k : ℕ} (h : n ≤ k) :
    cohomology I f F p k ⟶ cohomology I f F p n :=
  (tower I f F p).transitionMap h

/-- Every tower transition is the named quotient-cohomology transition. -/
theorem transition_eq (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p : ℕ) {n k : ℕ} (h : n ≤ k) :
    transition I f F p h = (tower I f F p).transitionMap h := rfl

/-- The canonical map `H^p(X, F) ⟶ H^p(X, F / I^n F)` induced by the quotient projection. -/
noncomputable def toQuotient (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p n : ℕ) :
    Hom.cohomology f F p ⟶ cohomology I f F p n :=
  (Hom.cohomologyFunctor f p).map (projection I f F n)

/-- `toQuotient` is cohomology of the sheaf-level projection. -/
theorem toQuotient_eq (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p n : ℕ) :
    toQuotient I f F p n = (Hom.cohomologyFunctor f p).map (projection I f F n) := rfl

section QuotientExactness

open CategoryTheory.MonoidalCategory

omit [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

set_option backward.isDefEq.respectTransparency false

/-- Successor quotient maps commute with the canonical projections. -/
theorem projection_comp_step (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) :
    projection I f F (n + 1) ≫ step I f F n = projection I f F n := by
  exact congrArg (fromRingedSpaceMap X)
    (PowerQuotientModule.projection_comp_step
      ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject (toRingedSpaceObj X F) n)

/-- Every sheaf-level transition commutes with the quotient projections. -/
theorem projection_comp_systemMap (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) {n k : ℕ} (h : n ≤ k) :
    projection I f F k ≫ (system I f F).map (homOfLE h).op = projection I f F n := by
  let t : (Functor.const ℕᵒᵖ).obj F ⟶ system I f F :=
    NatTrans.ofOpSequence (fun n ↦ projection I f F n) (fun n ↦ by
      change (𝟙 F) ≫ projection I f F n = projection I f F (n + 1) ≫
        (Functor.ofOpSequence (step I f F)).map (homOfLE n.le_succ).op
      rw [Functor.ofOpSequence_map_homOfLE_succ, Category.id_comp]
      exact (projection_comp_step I f F n).symm)
  have ht := t.naturality (homOfLE h).op
  exact ht.symm.trans (Category.id_comp _)

/-- The ambient cohomology maps commute with every quotient transition. -/
theorem toQuotient_comp_transition (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p : ℕ) {n k : ℕ} (h : n ≤ k) :
    toQuotient I f F p k ≫ transition I f F p h = toQuotient I f F p n := by
  change (Hom.cohomologyFunctor f p).map (projection I f F k) ≫
      (Hom.cohomologyFunctor f p).map ((system I f F).map (homOfLE h).op) = _
  rw [← Functor.map_comp, projection_comp_systemMap]
  rfl

/-- Uniform stabilization of the linear ranges implies the categorical Mittag-Leffler condition. -/
theorem isMittagLeffler_of_image_eq (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p c : ℕ)
    (himage : ∀ n k (h : n + c ≤ k),
      LinearMap.range (transition I f F p (Nat.le_trans (Nat.le_add_right n c) h)).hom =
        LinearMap.range (toQuotient I f F p n).hom) :
    (tower I f F p).IsMittagLeffler := by
  have hrange {M N : ModuleCat A} (g : M ⟶ N) :
      LinearMap.range (imageSubobject g).arrow.hom = LinearMap.range g.hom := by
    have hs : Function.Surjective (factorThruImageSubobject g) :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := hs x
      exact ⟨z, (congrArg (fun q : M ⟶ N ↦ q z) (imageSubobject_arrow_comp g)).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨factorThruImageSubobject g x,
        congrArg (fun q : M ⟶ N ↦ q x) (imageSubobject_arrow_comp g)⟩
  intro n
  refine ⟨n + c, Nat.le_add_right n c, ?_⟩
  intro k hk
  apply (ModuleCat.subobjectModule _).injective
  change LinearMap.range (imageSubobject
    (transition I f F p ((Nat.le_add_right n c).trans hk))).arrow.hom =
      LinearMap.range (imageSubobject (transition I f F p (Nat.le_add_right n c))).arrow.hom
  rw [hrange, hrange]
  exact (himage n k hk).trans (himage n (n + c) le_rfl).symm

private theorem pow_zero_toSubobject {X : Scheme.{u}} (J : X.IdealSheafData) :
    (J ^ 0).toSubobject = ⊤ := by
  apply top_unique
  apply (Scheme.IdealSubobject.le_iff_affineSectionIdeal_le _ _).mpr
  intro U
  rw [Scheme.IdealSubobject.affineSectionIdeal_toSubobject]
  simp

set_option maxHeartbeats 1000000 in
-- Converting the scheme and ringed-site ideal subobjects requires extra reduction.
private theorem unit_image_eq_pow {X : Scheme.{u}} (J : X.IdealSheafData) (n : ℕ) :
    PowerQuotientModule.actionImage J.toSubobject
        (SheafOfModules.unit X.ringCatSheaf) n = (J ^ n).toSubobject := by
  induction n with
  | zero =>
    exact (PowerQuotientModule.actionImage_zero J.toSubobject
      (SheafOfModules.unit X.ringCatSheaf)).trans (pow_zero_toSubobject J).symm
  | succ n ih =>
    calc
      _ = Scheme.IdealSubobject.product (X := X) J.toSubobject
          (PowerQuotientModule.actionImage J.toSubobject
            (SheafOfModules.unit X.ringCatSheaf) n) :=
        PowerQuotientModule.actionImage_unit_succ_product J.toSubobject n
      _ = Scheme.IdealSubobject.product (X := X) J.toSubobject (J ^ n).toSubobject :=
        congrArg (fun K : Scheme.IdealSubobject X ↦
          Scheme.IdealSubobject.product (X := X) J.toSubobject K) ih
      _ = (J * J ^ n).toSubobject := (Scheme.IdealSheafData.toSubobject_mul J (J ^ n)).symm
      _ = (J ^ (n + 1)).toSubobject :=
        congrArg (fun K : X.IdealSheafData ↦ K.toSubobject) (pow_succ' J n).symm

private theorem powerAction_tensorRight {X : Scheme.{u}} (J : X.IdealSheafData)
    (M N : X.Modules) (c : ℕ) :
    (α_ (RingedSpace.TensorPower.sheaf J.toModule c) M N).hom ≫
      powerAction J.toSubobject (M ⊗ N) c = powerAction J.toSubobject M c ▷ N := by
  induction c with
  | zero =>
    dsimp only [powerAction]
    simp only [Iso.trans_hom, whiskerRightIso]
    monoidal
  | succ c ih =>
    have h : powerAction J.toSubobject (M ⊗ N) c =
        (α_ (RingedSpace.TensorPower.sheaf J.toModule c) M N).inv ≫
          (powerAction J.toSubobject M c ▷ N) := by
      rw [← ih, Iso.inv_hom_id_assoc]
    dsimp only [powerAction]
    rw [h]
    dsimp only [SheafOfModules.RingedSite.IdealSheaf.action]
    simp only [Iso.trans_hom, whiskerRightIso, comp_whiskerRight]
    monoidal

private theorem powerAction_via_unit {X : Scheme.{u}} (J : X.IdealSheafData)
    (F : X.Modules) (c : ℕ) :
    (((ρ_ (RingedSpace.TensorPower.sheaf J.toModule c)).inv ≫
      (RingedSpace.TensorPower.sheaf J.toModule c ◁
        (RingedSpace.unitIsoTensorUnit X.toRingedSpace).inv) ≫
      powerAction J.toSubobject (SheafOfModules.unit X.ringCatSheaf) c) ▷ F) ≫
      ((RingedSpace.unitIsoTensorUnit X.toRingedSpace).hom ▷ F) ≫
      (λ_ F).hom = powerAction J.toSubobject F c := by
  let P := RingedSpace.TensorPower.sheaf J.toModule c
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e : U ≅ 𝟙_ X.Modules := RingedSpace.unitIsoTensorUnit X.toRingedSpace
  let r : U ⊗ F ≅ F := (e ▷ᵢ F) ≪≫ λ_ F
  have ht := powerAction_tensorRight J U F c
  have hn : P ◁ r.hom ≫ powerAction J.toSubobject F c =
      powerAction J.toSubobject (U ⊗ F) c ≫ r.hom :=
    powerAction_naturality J.toSubobject c r.hom
  change (((ρ_ P).inv ≫ (P ◁ e.inv) ≫ powerAction J.toSubobject U c) ▷ F) ≫
    (e.hom ▷ F) ≫ (λ_ F).hom = _
  calc
    _ = ((ρ_ P).inv ▷ F) ≫ ((P ◁ e.inv) ▷ F) ≫
        (α_ P U F).hom ≫ powerAction J.toSubobject (U ⊗ F) c ≫ r.hom := by
      rw [← Category.assoc (α_ P U F).hom, ht]
      dsimp only [r]
      simp only [comp_whiskerRight, Category.assoc, Iso.trans_hom, whiskerRightIso]
    _ = ((ρ_ P).inv ▷ F) ≫ ((P ◁ e.inv) ▷ F) ≫
        (α_ P U F).hom ≫ (P ◁ r.hom) ≫ powerAction J.toSubobject F c := by
      rw [← hn]
    _ = _ := by
      dsimp only [r]
      simp only [Iso.trans_hom, whiskerRightIso]
      monoidal
      simp only [whiskerLeftIso_refl, whiskerRightIso_refl, Iso.trans_refl, Iso.refl_trans,
        Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, triangle_assoc_comp_right_inv,
        Iso.symm_self_id, Iso.refl_hom, whiskerLeftIso_hom, Category.comp_id, Category.assoc,
        Category.id_comp, cancelIso, whiskerLeft_inv_hom_assoc]
      exact Category.id_comp _

/-- Tensor-power multiplication and ordinary ideal-power multiplication have the same image. -/
private theorem actionImage_eq_idealPowerProduct {X : Scheme.{u}} (J : X.IdealSheafData)
    (F : X.Modules) (n : ℕ) :
    PowerQuotientModule.actionImage J.toSubobject F n = idealPowerProductSubobject J F n := by
  let P := RingedSpace.TensorPower.sheaf J.toModule n
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e : U ≅ 𝟙_ X.Modules := RingedSpace.unitIsoTensorUnit X.toRingedSpace
  let a : P ≅ P ⊗ U := (ρ_ P).symm ≪≫ (P ◁ᵢ e.symm)
  let B := PowerQuotientModule.actionImage J.toSubobject U n
  let b := PowerQuotientModule.actionImageFactor J.toSubobject U n
  let t := (a.hom ≫ b) ▷ F
  have hfac : b ≫ B.arrow = powerAction J.toSubobject U n :=
    PowerQuotientModule.actionImageFactor_arrow J.toSubobject U n
  have ht : t ≫ action B F = powerAction J.toSubobject F n := by
    calc
      _ = ((a.hom ≫ b ≫ B.arrow) ▷ F) ≫ (e.hom ▷ F) ≫ (λ_ F).hom := by
        dsimp only [t, action]
        simp only [comp_whiskerRight, Category.assoc, Iso.trans_hom, whiskerRightIso_hom]
        rfl
      _ = ((a.hom ≫ powerAction J.toSubobject U n) ▷ F) ≫
          (e.hom ▷ F) ≫ (λ_ F).hom := by rw [hfac]
      _ = _ := powerAction_via_unit J F n
  haveI : Epi t := by
    dsimp only [t]
    change Epi ((tensorRight F).map (a.hom ≫ b))
    infer_instance
  calc
    _ = imageSubobject (action B F) := by
      change imageSubobject (powerAction J.toSubobject F n) = _
      rw [← ht, imageSubobject_comp_eq_of_epi_left]
    _ = imageSubobject (action (J ^ n).toSubobject F) :=
      congrArg (fun K : Subobject U ↦ imageSubobject (action K F)) (unit_image_eq_pow J n)
    _ = idealPowerProductSubobject J F n := by
      change _ = imageSubobject
        (action (J ^ n).toSubobject ((⊤ : Subobject F) : X.Modules) ≫ (⊤ : Subobject F).arrow)
      have hn := action_naturality (J ^ n).toSubobject (⊤ : Subobject F).arrow
      exact (imageSubobject_comp_eq_of_epi_left
        ((tensorLeft ((J ^ n).toModule : X.Modules)).map (⊤ : Subobject F).arrow)
        (action (J ^ n).toSubobject F)).symm.trans
          (congrArg (fun g : ((J ^ n).toModule ⊗ ((⊤ : Subobject F) : X.Modules)) ⟶ F ↦
            imageSubobject g) hn)

/-- The actual ideal-power image is killed by the quotient projection. -/
private theorem product_arrow_comp_projection (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) :
    (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F n).arrow ≫
      projection I f F n = 0 := by
  change (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F n).arrow ≫
    PowerQuotientModule.projection ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject F n = 0
  rw [← actionImage_eq_idealPowerProduct]
  exact imageSubobject_arrow_comp_eq_zero (cokernel.condition _)

/-- The ideal-power image and its quotient form the canonical short exact row. -/
private theorem quotient_shortExact (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (n : ℕ) :
    (ShortComplex.mk
      (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F n).arrow
      (projection I f F n) (product_arrow_comp_projection I f F n)).ShortExact := by
  have hi : (ShortComplex.mk
      (PowerQuotientModule.actionImage ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject F n).arrow
      (PowerQuotientModule.projection ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject F n)
      (imageSubobject_arrow_comp_eq_zero (cokernel.condition _))).ShortExact := by
    refine ⟨ShortComplex.exact_of_g_is_cokernel _ ?_⟩
    exact isCokernelOfComp (factorThruImageSubobject _) _ (cokernelIsCokernel _)
      (imageSubobject_arrow_comp_eq_zero (cokernel.condition _)) (imageSubobject_arrow_comp _)
  have hs (K : Subobject F)
      (he : PowerQuotientModule.actionImage
        ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject F n = K)
      (hz : K.arrow ≫ PowerQuotientModule.projection
        ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject F n = 0) :
      (ShortComplex.mk K.arrow
        (PowerQuotientModule.projection ((idealSheafDataOfIdealOnSpec I).comap f).toSubobject F n)
        hz).ShortExact := by
    cases he
    exact hi
  exact hs _ (actionImage_eq_idealPowerProduct
    ((idealSheafDataOfIdealOnSpec I).comap f) F n) (product_arrow_comp_projection I f F n)

/-- The quotient rows give exact cohomology sequences with compatible connecting maps. -/
private theorem quotient_cohomology_exact (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p : ℕ) :
    ∃ δ : ∀ n, cohomology I f F p n ⟶ IdealPowerCohomology.stage I f F (p + 1) n,
      (∀ n, Function.Exact (IdealPowerCohomology.toAmbient I f F p n).hom
        (toQuotient I f F p n).hom) ∧
      (∀ n, Function.Exact (toQuotient I f F p n).hom (δ n).hom) ∧
      (∀ n, Function.Exact (δ n).hom
        (IdealPowerCohomology.toAmbient I f F (p + 1) n).hom) ∧
      (∀ n k (h : n ≤ k), transition I f F p h ≫ δ n =
        δ k ≫ IdealPowerCohomology.transition I f F (p + 1) h) := by
  let S (n : ℕ) : ShortComplex X.Modules :=
    ShortComplex.mk
      (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F n).arrow
      (projection I f F n) (product_arrow_comp_projection I f F n)
  have hS (n : ℕ) : (S n).ShortExact := quotient_shortExact I f F n
  let R := ModuleCat.restrictScalars (globalSectionsMap f)
  let δ (n : ℕ) := R.map
    (RingedSpace.moduleCohomologyAtOpenBoundary (⊤ : X.Opens) (hS n) p)
  refine ⟨δ, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (RingedSpace.moduleCohomologyAtOpenBoundary_exact (⊤ : X.Opens) (hS n) p).1
  · intro n
    exact (RingedSpace.moduleCohomologyAtOpenBoundary_exact (⊤ : X.Opens) (hS n) p).2.1
  · intro n
    exact (RingedSpace.moduleCohomologyAtOpenBoundary_exact (⊤ : X.Opens) (hS n) p).2.2
  · intro n k h
    let T := Functor.ofOpSequence (IdealPowerCohomology.productStep I f F)
    let j : T ⟶ (Functor.const ℕᵒᵖ).obj F :=
      NatTrans.ofOpSequence
        (fun n ↦ (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F n).arrow)
        (fun n ↦ by
          change (Functor.ofOpSequence (IdealPowerCohomology.productStep I f F)).map
            (homOfLE n.le_succ).op ≫ _ = _ ≫ 𝟙 F
          rw [Functor.ofOpSequence_map_homOfLE_succ, Category.comp_id]
          exact Subobject.ofLE_arrow _)
    let φ : S k ⟶ S n :=
      { τ₁ := T.map (homOfLE h).op
        τ₂ := 𝟙 F
        τ₃ := (system I f F).map (homOfLE h).op
        comm₁₂ := j.naturality (homOfLE h).op
        comm₂₃ := by
          change (𝟙 F) ≫ projection I f F n =
            projection I f F k ≫ (system I f F).map (homOfLE h).op
          rw [Category.id_comp]
          exact (projection_comp_systemMap I f F h).symm }
    have hT : (Hom.cohomologyFunctor f (p + 1)).map (T.map (homOfLE h).op) =
        IdealPowerCohomology.transition I f F (p + 1) h := by
      let α : T ⋙ Hom.cohomologyFunctor f (p + 1) ⟶
          IdealPowerCohomology.tower I f F (p + 1) :=
        NatTrans.ofOpSequence (fun n ↦ 𝟙 _) (fun n ↦ by
          change (Hom.cohomologyFunctor f (p + 1)).map
              ((Functor.ofOpSequence (IdealPowerCohomology.productStep I f F)).map
                (homOfLE n.le_succ).op) ≫ 𝟙 _ =
            𝟙 _ ≫ (Functor.ofOpSequence (IdealPowerCohomology.step I f F (p + 1))).map
              (homOfLE n.le_succ).op
          simp only [Functor.ofOpSequence_map_homOfLE_succ, Category.comp_id, Category.id_comp]
          rfl)
      have hα := α.naturality (homOfLE h).op
      change (Hom.cohomologyFunctor f (p + 1)).map (T.map (homOfLE h).op) ≫ 𝟙 _ =
        𝟙 _ ≫ IdealPowerCohomology.transition I f F (p + 1) h at hα
      simpa only [Category.comp_id, Category.id_comp] using hα
    have hn := R.congr_map (RingedSpace.moduleCohomologyAtOpenBoundary_naturality
      (⊤ : X.Opens) (hS k) (hS n) φ p)
    have hn' := hn
    simp only [Functor.map_comp] at hn'
    change transition I f F p h ≫ δ n =
      δ k ≫ (Hom.cohomologyFunctor f (p + 1)).map (T.map (homOfLE h).op) at hn'
    exact hn'.trans (congrArg (fun g ↦ δ k ≫ g) hT)

end QuotientExactness

/-- A single exponent `c` witnessing kernel control, Mittag-Leffler, and stable images for
the quotient cohomology tower. -/
structure Stabilization (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) (p c : ℕ) : Prop where
  /-- Kernels of maps to quotient cohomology lie in the stated adic submodule. -/
  ker_le :
    ∀ (n : ℕ), c ≤ n →
      LinearMap.ker (toQuotient I f F p n).hom ≤
        Ideal.PowerSubmodule.stage I (Hom.cohomology f F p) (n - c)
  /-- The inverse system `n ↦ H^p(X, F / I^n F)` is Mittag-Leffler. -/
  isMittagLeffler : (tower I f F p).IsMittagLeffler
  /-- Images of late transitions agree with the image from ambient cohomology. -/
  image_eq :
    ∀ (n k : ℕ) (h : n + c ≤ k),
      LinearMap.range (transition I f F p (Nat.le_trans (Nat.le_add_right n c) h)).hom =
        LinearMap.range (toQuotient I f F p n).hom

namespace Stabilization

/-- Package the three quotient-cohomology stabilization clauses at a shared exponent `c`. -/
def ofClauses {I : Ideal A} {f : X ⟶ Spec (CommRingCat.of A)}
    {F : X.Modules} {p c : ℕ}
    (ker_le :
      ∀ (n : ℕ), c ≤ n →
        LinearMap.ker (toQuotient I f F p n).hom ≤
          Ideal.PowerSubmodule.stage I (Hom.cohomology f F p) (n - c))
    (isMittagLeffler : (tower I f F p).IsMittagLeffler)
    (image_eq :
      ∀ (n k : ℕ) (h : n + c ≤ k),
        LinearMap.range (transition I f F p (Nat.le_trans (Nat.le_add_right n c) h)).hom =
          LinearMap.range (toQuotient I f F p n).hom) :
    Stabilization I f F p c where
  ker_le := ker_le
  isMittagLeffler := isMittagLeffler
  image_eq := image_eq

/-- All defining conditions of an affine-base quotient cohomology stabilization, exposed
together. -/
theorem spec {I : Ideal A} {f : X ⟶ Spec (CommRingCat.of A)}
    {F : X.Modules} {p c : ℕ} (D : Stabilization I f F p c) :
    (∀ n, c ≤ n →
        LinearMap.ker (toQuotient I f F p n).hom ≤
          Ideal.PowerSubmodule.stage I (Hom.cohomology f F p) (n - c)) ∧
      (tower I f F p).IsMittagLeffler ∧
      (∀ n k (h : n + c ≤ k),
        LinearMap.range (transition I f F p (Nat.le_trans (Nat.le_add_right n c) h)).hom =
          LinearMap.range (toQuotient I f F p n).hom) := by
  exact ⟨D.ker_le, D.isMittagLeffler, D.image_eq⟩

end Stabilization

section ExistsStabilization

variable [hA : IsNoetherianRing A]

include hA

/-- For a proper morphism to the spectrum of a Noetherian ring and a coherent sheaf, some `c`
witnesses all three quotient-cohomology stabilization clauses. -/
theorem existsStabilization (I : Ideal A)
    (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f]
    (F : X.Modules) [F.IsCoherent] (p : ℕ) :
    ∃ c : ℕ, Stabilization I f F p c := by
  obtain ⟨a, ⟨Da⟩⟩ := IdealPowerCohomology.existsComparison I f F p
  obtain ⟨b, ⟨Db⟩⟩ := IdealPowerCohomology.existsComparison I f F (p + 1)
  obtain ⟨δ, h0, h1, h2, hnat⟩ := quotient_cohomology_exact I f F p
  let c := a + b
  have hbound (n : ℕ) (ha : a ≤ n) :
      LinearMap.range (IdealPowerCohomology.toAmbient I f F p n).hom ≤
        Ideal.PowerSubmodule.stage I (Hom.cohomology f F p) (n - a) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_sub_cancel_left]
    rintro x ⟨y, rfl⟩
    have hy := (Da.forward.app (op t) y).property
    have he := congrArg (fun q ↦ q y) (Da.forward_spec t)
    exact he ▸ hy
  have hkernel : ∀ n, c ≤ n →
      LinearMap.ker (toQuotient I f F p n).hom ≤
        Ideal.PowerSubmodule.stage I (Hom.cohomology f F p) (n - c) := by
    intro n hn
    calc
      _ = LinearMap.range (IdealPowerCohomology.toAmbient I f F p n).hom :=
        LinearMap.exact_iff.mp (h0 n)
      _ ≤ Ideal.PowerSubmodule.stage I (Hom.cohomology f F p) (n - a) :=
        hbound n (by dsimp [c] at hn; omega)
      _ ≤ _ := Ideal.PowerSubmodule.stage_antitone I (by dsimp [c]; omega)
  have himage : ∀ n k (h : n + c ≤ k),
      LinearMap.range (transition I f F p (Nat.le_trans (Nat.le_add_right n c) h)).hom =
        LinearMap.range (toQuotient I f F p n).hom := by
    intro n k h
    have hnk : n ≤ k := Nat.le_trans (Nat.le_add_right n c) h
    have hbk : b ≤ k := by dsimp [c] at h; omega
    have hsub : n ≤ k - b := by dsimp [c] at h; omega
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      apply (h1 n _).mp
      have hz : δ k y ∈ LinearMap.ker
          (IdealPowerCohomology.toAmbient I f F (p + 1) k).hom :=
        (h2 k).apply_apply_eq_zero y
      have hz' : IdealPowerCohomology.transition I f F (p + 1) (Nat.sub_le k b)
          (δ k y) = 0 := by
        have hm := (Db.ker_eq k hbk) ▸ hz
        exact hm
      have ht : IdealPowerCohomology.transition I f F (p + 1) hnk =
          IdealPowerCohomology.transition I f F (p + 1) (Nat.sub_le k b) ≫
            IdealPowerCohomology.transition I f F (p + 1) hsub :=
        (IdealPowerCohomology.tower I f F (p + 1)).map_comp
          (homOfLE (Nat.sub_le k b)).op (homOfLE hsub).op
      have hkill : IdealPowerCohomology.transition I f F (p + 1) hnk (δ k y) = 0 := by
        rw [ht]
        change IdealPowerCohomology.transition I f F (p + 1) hsub
          (IdealPowerCohomology.transition I f F (p + 1) (Nat.sub_le k b) (δ k y)) = 0
        rw [hz', map_zero]
      exact (congrArg (fun q ↦ q y) (hnat n k hnk)).trans hkill
    · rintro x ⟨z, rfl⟩
      exact ⟨toQuotient I f F p k z,
        congrArg (fun q ↦ q z) (toQuotient_comp_transition I f F p hnk)⟩
  exact ⟨c, {
    ker_le := hkernel
    isMittagLeffler := isMittagLeffler_of_image_eq I f F p c himage
    image_eq := himage }⟩


/-- Some `c` controls kernels of `H^p(X, F) ⟶ H^p(X, F / I^n F)` by `I^(n-c) H^p(X, F)`
for all `n ≥ c`. -/
theorem ker_le (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f]
    (F : X.Modules) [F.IsCoherent] (p : ℕ) :
    ∃ c : ℕ, ∀ n, c ≤ n →
      LinearMap.ker (toQuotient I f F p n).hom ≤
        Ideal.PowerSubmodule.stage I (Hom.cohomology f F p) (n - c) := by
  obtain ⟨c, hc⟩ := existsStabilization I f F p
  exact ⟨c, hc.ker_le⟩

/-- The inverse system `n ↦ H^p(X, F / I^n F)` satisfies the Mittag-Leffler condition. -/
theorem isMittagLeffler (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f]
    (F : X.Modules) [F.IsCoherent] (p : ℕ) :
    SequentialInverseSystem.IsMittagLeffler (tower I f F p) := by
  obtain ⟨c, hc⟩ := existsStabilization I f F p
  exact hc.isMittagLeffler

/-- Some `c` makes images of `H^p(F / I^k F) ⟶ H^p(F / I^n F)` agree with the image from
`H^p(F)` whenever `k ≥ n + c`. -/
theorem image_eq (I : Ideal A) (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f]
    (F : X.Modules) [F.IsCoherent] (p : ℕ) :
    ∃ c : ℕ, ∀ n k (h : n + c ≤ k),
      LinearMap.range (transition I f F p (Nat.le_trans (Nat.le_add_right n c) h)).hom =
        LinearMap.range (toQuotient I f F p n).hom := by
  obtain ⟨c, hc⟩ := existsStabilization I f F p
  exact ⟨c, hc.image_eq⟩

end ExistsStabilization

end AlgebraicGeometry.Scheme.Hom.IdealPowerCohomology.Quotient
