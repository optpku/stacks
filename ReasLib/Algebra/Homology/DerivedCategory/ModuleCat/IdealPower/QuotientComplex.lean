module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Quotient
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal.Change
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Category.CommRingCat.IdealPower
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import ReasLib.CategoryTheory.Pro.Sequential.Shift
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived ideal-power tensor and quotient-complex systems

For a cochain complex `M` over a commutative ring `A`, this leaf owns both sides of the
comparison

`M ⊗ᴸ[A] (A ⧸ I ^ (n + 1))[0] ⟶ M / I ^ (n + 1) M`.

The zero-based sequential facade represents the positive exponents: stage `n` means exponent
`n + 1`.  The comparison map is concrete.  It is the two-variable derived-tensor counit followed
by the chain map which keeps the unique degree-zero summand and applies the standard
right-tensor/quotient equivalence.  Only compatibility and the pro-isomorphism theorem are proof
obligations; no stagewise isomorphism is asserted.

-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape
open Opposite

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower.QuotientComplex

variable {A : Type u} [CommRing A]

/-- The termwise quotient of `M` by `I ^ (n + 1)`, regarded as an `A`-linear cochain complex. -/
@[stacks 0G9M "positive ideal-power quotient complex"]
abbrev quotientComplex (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    CochainComplex (ModuleCat A) ℤ :=
  HomologicalComplex.ModIdeal.restrictedComplex (I ^ (n + 1)) M

/-- The derived-category object represented by the positive ideal-power quotient complex at stage `n`. -/
@[stacks 0G9M "positive ideal-power quotient-complex stage"]
abbrev stage (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    DerivedCategory (ModuleCat A) :=
  DerivedCategory.Q.obj (quotientComplex I M n)

/-- The transition from quotient exponent `n + 2` to exponent `n + 1`. -/
@[stacks 0G9M "positive ideal-power quotient-complex transition"]
noncomputable abbrev step (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    stage I M (n + 1) ⟶ stage I M n :=
  DerivedCategory.Q.map
    (HomologicalComplex.ModIdeal.restrictedOfLE
      (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) M)

/-- The sequential inverse system of termwise positive ideal-power quotient complexes. -/
@[stacks 0G9M "positive ideal-power quotient-complex system"]
noncomputable abbrev system (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    SequentialInverseSystem (DerivedCategory (ModuleCat A)) :=
  Functor.ofOpSequence (X := fun n ↦ stage I M n) (step I M)

/-- The underlying `A`-module of the canonical positive quotient-ring stage
`CommRingCat.IdealPower.Positive.stage I n`.  This is a comparison model for the existing
ideal-power tower, not a new tower owner. -/
@[stacks 0G9M "positive ideal-power quotient-ring module"]
abbrev ringStage (I : Ideal A) (n : ℕ) : ModuleCat A :=
  ModuleCat.of A (CommRingCat.IdealPower.Positive.stage I n : Type u)

/-- The quotient-ring stage is canonically the regular-module stage of
`Ideal.PowerQuotient.positiveSystem`. -/
@[stacks 0G9M "quotient-ring and regular-module ideal-power stages"]
noncomputable def ringStageIso (I : Ideal A) (n : ℕ) :
    ringStage I n ≅
      Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n :=
  ((TensorProduct.lid A (A ⧸ I ^ (n + 1))).symm ≪≫ₗ
    TensorProduct.tensorQuotEquivQuotSMul A (I ^ (n + 1))).toModuleIso

/-- The `A`-linear map underlying the canonical quotient-ring transition
`CommRingCat.IdealPower.Positive.step I n`. -/
@[stacks 0G9M "positive ideal-power quotient-ring module transition"]
noncomputable abbrev ringStep (I : Ideal A) (n : ℕ) :
    ringStage I (n + 1) ⟶ ringStage I n :=
  ModuleCat.ofHom
    ((Ideal.Quotient.factorₐ A
      (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))).toLinearMap)

/-- The quotient-ring/module-stage comparison commutes with the canonical positive
ideal-power transitions. -/
@[stacks 0G9M "naturality of the quotient-ring stage comparison"]
theorem ringStageIso_hom_naturality (I : Ideal A) (n : ℕ) :
    ringStep I n ≫ (ringStageIso I n).hom =
      (ringStageIso I (n + 1)).hom ≫
        Ideal.PowerQuotient.positiveStep I (ModuleCat.of A A) n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn' x ?_
  intro a
  change TensorProduct.tensorQuotEquivQuotSMul A (I ^ (n + 1))
      (1 ⊗ₜ[A] Ideal.Quotient.mk _ a) =
    (AdicCompletion.transitionMap I A (Nat.le_succ (n + 1)))
      (TensorProduct.tensorQuotEquivQuotSMul A (I ^ (n + 1 + 1))
        (1 ⊗ₜ[A] Ideal.Quotient.mk _ a))
  simp only [TensorProduct.tensorQuotEquivQuotSMul_tmul_mk]
  rfl

/-- The degree-zero cochain model of the canonical positive quotient-ring stage. -/
@[stacks 0G9M "positive ideal-power quotient-ring complex"]
abbrev singleStage (I : Ideal A) (n : ℕ) : CochainComplex (ModuleCat A) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).obj
    (ringStage I n)

/-- Applying the degree-zero single-complex functor to `ringStageIso` identifies the ring-stage
model with the existing regular-module quotient stage. -/
@[stacks 0G9M "degree-zero quotient-ring and regular-module stages"]
noncomputable def singleStageIso (I : Ideal A) (n : ℕ) :
    singleStage I n ≅
      (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).obj
        (Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n) :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).mapIso
    (ringStageIso I n)

/-- The cochain map between consecutive degree-zero quotient-ring stages. -/
@[stacks 0G9M "positive ideal-power quotient-ring complex transition"]
noncomputable abbrev singleStep (I : Ideal A) (n : ℕ) :
    singleStage I (n + 1) ⟶ singleStage I n :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).map
    (ringStep I n)

/-- The derived tensor stage `M ⊗ᴸ[A] (A ⧸ I ^ (n + 1))[0]`. -/
@[stacks 0G9M "positive ideal-power derived tensor stage"]
noncomputable abbrev standardStage
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    DerivedCategory (ModuleCat A) :=
  (DerivedTensor.Bifunctor.leftFunctor (DerivedCategory.Q.obj M)).obj
    (DerivedCategory.Q.obj (singleStage I n))

/-- The derived-tensor transition induced by the canonical quotient-ring map. -/
@[stacks 0G9M "positive ideal-power derived tensor transition"]
noncomputable def standardStep
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    standardStage I M (n + 1) ⟶ standardStage I M n :=
  (DerivedTensor.Bifunctor.leftFunctor (DerivedCategory.Q.obj M)).map
    (DerivedCategory.Q.map (singleStep I n))

/-- The sequential inverse system `n ↦ M ⊗ᴸ[A] (A ⧸ I ^ (n + 1))[0]`. -/
@[stacks 0G9M "positive ideal-power derived tensor system"]
noncomputable def standardSystem
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    SequentialInverseSystem (DerivedCategory (ModuleCat A)) :=
  Functor.ofOpSequence (X := fun n ↦ standardStage I M n) (standardStep I M)

/-- At the surviving degree-zero summand, right tensoring by `A ⧸ I ^ (n + 1)` is the
corresponding termwise quotient of `M`. -/
@[stacks 0G9M "right tensor with an ideal quotient in one cochain degree"]
noncomputable def quotientTermIso
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i : ℤ) :
    ((curriedTensor (ModuleCat A)).obj (M.X i)).obj ((singleStage I n).X 0) ≅
      (quotientComplex I M n).X i :=
  ((curriedTensor (ModuleCat A)).obj (M.X i)).mapIso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        (ringStage I n)) ≪≫
    HomologicalComplex.Hom.isoApp
      (HomologicalComplex.ModIdeal.tensorRightQuotientIso (I ^ (n + 1)) M) i

/-- If a tensor summand has second degree zero and total degree `i`, then its first degree is
`i`. -/
@[stacks 0G9M "degree bookkeeping for the surviving tensor summand"]
theorem firstDegree_eq
    {p q i : ℤ}
    (h : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = i)
    (hq : q = 0) : p = i := by
  change p + q = i at h
  simpa [hq] using h

/-- The map on a tensor summand whose second degree is zero, transported to the unique surviving
first degree. -/
@[stacks 0G9M "surviving degree-zero tensor summand map"]
noncomputable def zeroSummandMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ)
    {p i : ℤ} (hpi : p = i) :
    ((curriedTensor (ModuleCat A)).obj (M.X p)).obj ((singleStage I n).X 0) ⟶
      (quotientComplex I M n).X i :=
  eqToHom
      (congrArg
        (fun k ↦ ((curriedTensor (ModuleCat A)).obj (M.X k)).obj ((singleStage I n).X 0))
        hpi) ≫
    (quotientTermIso I M n i).hom

/-- The summand map defining the tensor-to-quotient comparison: only the degree-zero quotient
ring summand survives. -/
@[stacks 0G9M "tensor-to-quotient summand map"]
noncomputable def summandMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i p q : ℤ)
    (h : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = i) :
    ((curriedTensor (ModuleCat A)).obj (M.X p)).obj ((singleStage I n).X q) ⟶
      (quotientComplex I M n).X i :=
  dite (q = 0)
    (fun hq ↦
      eqToHom
          (congrArg
            (fun k ↦ ((curriedTensor (ModuleCat A)).obj (M.X p)).obj ((singleStage I n).X k))
            hq) ≫
        zeroSummandMap I M n (firstDegree_eq h hq))
    (fun _ ↦ 0)

/-- The degree-`i` component of the ordinary tensor-complex comparison with the termwise
quotient complex. -/
@[stacks 0G9M "ordinary tensor-to-quotient component"]
noncomputable def quotientTensorComponent
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i : ℤ) :
    (HomologicalComplex.tensorObj M (singleStage I n)).X i ⟶
      (quotientComplex I M n).X i :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := M) (K₂ := singleStage I n)
    (F := curriedTensor (ModuleCat A)) (c := ComplexShape.up ℤ)
    (A := (quotientComplex I M n).X i) (j := i)
    (summandMap I M n i)

set_option backward.isDefEq.respectTransparency false in
/-- The surviving tensor summand comparison commutes with the differential. -/
theorem quotientTermIso_hom_comm
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i j : ℤ) :
    (quotientTermIso I M n i).hom ≫ (quotientComplex I M n).d i j =
      ((curriedTensor (ModuleCat A)).map (M.d i j)).app ((singleStage I n).X 0) ≫
        (quotientTermIso I M n j).hom := by
  let e := HomologicalComplex.ModIdeal.tensorRightQuotientIso (I ^ (n + 1)) M
  let h := (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) (ringStage I n)).hom
  change (((curriedTensor (ModuleCat A)).obj (M.X i)).map h ≫ e.hom.f i) ≫
      (quotientComplex I M n).d i j =
    ((curriedTensor (ModuleCat A)).map (M.d i j)).app ((singleStage I n).X 0) ≫
      (((curriedTensor (ModuleCat A)).obj (M.X j)).map h ≫ e.hom.f j)
  rw [Category.assoc, e.hom.comm i j]
  change ((curriedTensor (ModuleCat A)).obj (M.X i)).map h ≫
      ((curriedTensor (ModuleCat A)).map (M.d i j)).app (ringStage I n) ≫ e.hom.f j =
    ((curriedTensor (ModuleCat A)).map (M.d i j)).app ((singleStage I n).X 0) ≫
      ((curriedTensor (ModuleCat A)).obj (M.X j)).map h ≫ e.hom.f j
  simpa only [Category.assoc, singleStage, CochainComplex.singleFunctor,
    CochainComplex.singleFunctors] using congrArg (fun f ↦ f ≫ e.hom.f j)
      (((curriedTensor (ModuleCat A)).map (M.d i j)).naturality h)

/-- The vertical differential vanishes when the right complex is concentrated in degree zero. -/
theorem singleStage_d₂
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (p q j : ℤ) :
    HomologicalComplex.mapBifunctor.d₂ M (singleStage I n) (curriedTensor (ModuleCat A))
      (up ℤ) p q j = 0 := by
  rw [HomologicalComplex.mapBifunctor.d₂_eq' M (singleStage I n)
    (curriedTensor (ModuleCat A)) (up ℤ) p (show (up ℤ).Rel q (q + 1) from rfl) j]
  simp only [singleStage, CochainComplex.singleFunctor_obj_d,
    Functor.map_zero, Limits.zero_comp, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise tensor-to-quotient components commute with the cochain differential. -/
@[stacks 0G9M "tensor-to-quotient differential compatibility"]
theorem quotientTensorComponent_comm
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    quotientTensorComponent I M n i ≫ (quotientComplex I M n).d i j =
      (HomologicalComplex.tensorObj M (singleStage I n)).d i j ≫
        quotientTensorComponent I M n j := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  by_cases hq : q = 0
  · subst q
    have hp := firstDegree_eq hpq rfl
    subst p
    simp only [← Category.assoc, quotientTensorComponent,
      HomologicalComplex.ι_mapBifunctorDesc]
    rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
      singleStage_d₂, add_zero]
    rw [HomologicalComplex.mapBifunctor.d₁_eq M (singleStage I n)
      (curriedTensor (ModuleCat A)) (up ℤ) hij 0 j (by simp)]
    have hε : (up ℤ).ε₁ (up ℤ) (up ℤ) (i, (0 : ℤ)) = 1 := rfl
    rw [hε, one_smul]
    simp only [Category.assoc, HomologicalComplex.ι_mapBifunctorDesc,
      summandMap, zeroSummandMap, eqToHom_refl, Category.id_comp]
    exact quotientTermIso_hom_comm I M n i j
  · exact (Functor.map_isZero ((curriedTensor (ModuleCat A)).obj (M.X p))
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 (ringStage I n) q hq)).eq_of_src _ _

/-- The concrete chain map from ordinary tensor totalization to termwise reduction. -/
@[stacks 0G9M "ordinary tensor-to-quotient comparison"]
noncomputable def quotientTensorMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    HomologicalComplex.tensorObj M (singleStage I n) ⟶ quotientComplex I M n where
  f i := quotientTensorComponent I M n i
  comm' i j hij := quotientTensorComponent_comm I M n i j hij

/-- The degree-`i` map of `quotientTensorMap` is the descended summand comparison. -/
@[simp, stacks 0G9M "component formula for the tensor-to-quotient map"]
theorem quotientTensorMap_f
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i : ℤ) :
    (quotientTensorMap I M n).f i = quotientTensorComponent I M n i := rfl

/-- The stage comparison from derived tensor to the termwise quotient complex. -/
@[stacks 0G9M "derived tensor-to-quotient stage comparison"]
noncomputable def comparisonApp
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    standardStage I M n ⟶ stage I M n :=
  DerivedTensor.Bifunctor.counitAppOfQ M (singleStage I n) ≫
    DerivedCategory.Q.map (quotientTensorMap I M n)

set_option backward.isDefEq.respectTransparency false in
/-- The quotient comparison sends a pure tensor to the class of its scalar multiple. -/
theorem quotientTermIso_hom_tmul_mk
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i : ℤ)
    (x : M.X i) (a : A) :
    (quotientTermIso I M n i).hom (x ⊗ₜ[A] Ideal.Quotient.mk (I ^ (n + 1)) a) =
      Submodule.Quotient.mk (a • x) := by
  change Ideal.Quotient.tensorModuleEquiv (I ^ (n + 1)) (M.X i)
      (Ideal.Quotient.mk _ a ⊗ₜ[A] x) = _
  rw [Ideal.Quotient.tensorModuleEquiv_tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The surviving tensor summand comparison is natural in the quotient exponent. -/
theorem quotientTermIso_step
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i : ℤ) :
    ((curriedTensor (ModuleCat A)).obj (M.X i)).map ((singleStep I n).f 0) ≫
        (quotientTermIso I M n i).hom =
      (quotientTermIso I M (n + 1) i).hom ≫
        (HomologicalComplex.ModIdeal.restrictedOfLE
          (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) M).f i := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  refine Quotient.inductionOn' y ?_
  intro a
  change (quotientTermIso I M n i).hom
      (x ⊗ₜ[A] Ideal.Quotient.mk (I ^ (n + 1)) a) =
    HomologicalComplex.ModIdeal.restrictedOfLELinear
      (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) M i
      ((quotientTermIso I M (n + 1) i).hom
        (x ⊗ₜ[A] Ideal.Quotient.mk (I ^ (n + 1 + 1)) a))
  rw [quotientTermIso_hom_tmul_mk, quotientTermIso_hom_tmul_mk]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary tensor-to-quotient comparison commutes with consecutive quotient maps. -/
theorem quotientTensorMap_step
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    HomologicalComplex.tensorHom (𝟙 M) (singleStep I n) ≫ quotientTensorMap I M n =
      quotientTensorMap I M (n + 1) ≫
        HomologicalComplex.ModIdeal.restrictedOfLE
          (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) M := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  by_cases hq : q = 0
  · subst q
    have hp := firstDegree_eq hpq rfl
    subst p
    simp only [HomologicalComplex.comp_f, quotientTensorMap_f,
      HomologicalComplex.tensorHom, HomologicalComplex.ι_mapBifunctorMap_assoc,
      HomologicalComplex.id_f, Functor.map_id, NatTrans.id_app, Category.id_comp,
      quotientTensorComponent, HomologicalComplex.ι_mapBifunctorDesc,
      HomologicalComplex.ι_mapBifunctorDesc_assoc, summandMap,
      zeroSummandMap, eqToHom_refl, Category.id_comp]
    exact quotientTermIso_step I M n i
  · exact (Functor.map_isZero ((curriedTensor (ModuleCat A)).obj (M.X p))
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 (ringStage I (n + 1)) q hq)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary tensor model of the derived source functor is natural in both inputs. -/
theorem quotientTensorSourceObjIso_naturality
    {K K' L L' : CochainComplex (ModuleCat.{u} A) ℤ}
    (a : K ⟶ K') (b : L ⟶ L') :
    (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} A)).map
        (Prod.mkHom ((HomotopyCategory.quotient _ _).map a)
          ((HomotopyCategory.quotient _ _).map b)) ≫
        (DerivedTensor.Bifunctor.sourceFunctorObjIso K' L').hom =
      (DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom a b) := by
  have hmap :
      (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} A)).map
          (Prod.mkHom ((HomotopyCategory.quotient _ _).map a)
            ((HomotopyCategory.quotient _ _).map b)) =
        DerivedCategory.Qh.map
          (((HomotopyCategory.quotient _ _).map a) ⊗ₘ
            ((HomotopyCategory.quotient _ _).map b)) := by
    simp only [tensorHom_def, Functor.map_comp]
    rfl
  rw [hmap]
  change DerivedCategory.Qh.map
      (((HomotopyCategory.quotient _ _).map a) ⊗ₘ
        ((HomotopyCategory.quotient _ _).map b)) ≫
      (DerivedCategory.Qh.map (Functor.LaxMonoidal.μ
        (HomotopyCategory.quotient (ModuleCat.{u} A) (up ℤ)) K' L') ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).hom.app (K' ⊗ L')) =
    (DerivedCategory.Qh.map (Functor.LaxMonoidal.μ
        (HomotopyCategory.quotient (ModuleCat.{u} A) (up ℤ)) K L) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).hom.app (K ⊗ L)) ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom a b)
  rw [← Category.assoc, ← Functor.map_comp,
    Functor.LaxMonoidal.μ_natural, Functor.map_comp, Category.assoc,
    DerivedCategory.quotientCompQhIso_hom_naturality]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical tensor counit on localized cochain complexes.
This is the natural transformation obtained by transporting the homotopy counit
along the two localization comparisons. -/
theorem quotientTensorCounit_naturality
    {K L K' L' : CochainComplex (ModuleCat.{u} A) ℤ}
    (α : K ⟶ K') (β : L ⟶ L') :
    DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom (DerivedCategory.Q.map α) (DerivedCategory.Q.map β)) ≫
        DerivedTensor.Bifunctor.counitAppOfQ K' L' =
      DerivedTensor.Bifunctor.counitAppOfQ K L ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom α β) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u} A) (up ℤ)
  let t := NatIso.prod (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A))
    (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A))
  let s : (q.prod q) ⋙ DerivedTensor.Bifunctor.sourceFunctor ≅
      MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} A) ℤ) ⋙ DerivedCategory.Q :=
    NatIso.ofComponents (fun Z ↦ DerivedTensor.Bifunctor.sourceFunctorObjIso Z.1 Z.2)
      (fun φ ↦ quotientTensorSourceObjIso_naturality φ.1 φ.2)
  let η := Functor.whiskerRight t.inv DerivedTensor.Bifunctor.functor ≫
    Functor.whiskerLeft (q.prod q) DerivedTensor.Bifunctor.counit ≫ s.hom
  exact η.naturality (Prod.mkHom α β)

set_option backward.isDefEq.respectTransparency false in
/-- Consecutive derived tensor-to-quotient comparisons commute with the explicit ideal-power
transitions. -/
@[stacks 0G9M "explicit transition compatibility of the derived tensor comparison"]
theorem comparisonApp_step
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    standardStep I M n ≫ comparisonApp I M n =
      comparisonApp I M (n + 1) ≫ step I M n := by
  have hc : standardStep I M n ≫ DerivedTensor.Bifunctor.counitAppOfQ M (singleStage I n) =
      DerivedTensor.Bifunctor.counitAppOfQ M (singleStage I (n + 1)) ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom (𝟙 M) (singleStep I n)) := by
    change DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom (𝟙 (DerivedCategory.Q.obj M))
          (DerivedCategory.Q.map (singleStep I n))) ≫
        DerivedTensor.Bifunctor.counitAppOfQ M (singleStage I n) =
      DerivedTensor.Bifunctor.counitAppOfQ M (singleStage I (n + 1)) ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom (𝟙 M) (singleStep I n))
    simpa only [Functor.map_id] using
      quotientTensorCounit_naturality (𝟙 M) (singleStep I n)
  simp only [comparisonApp, ← Category.assoc]
  rw [hc]
  simp only [Category.assoc, ← Functor.map_comp, quotientTensorMap_step]

set_option backward.isDefEq.respectTransparency false in
/-- The stage comparisons commute with the successor maps of the two inverse systems. -/
@[stacks 0G9M "naturality of the derived tensor-to-quotient comparison"]
theorem comparisonApp_naturality
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (standardSystem I M).stepMap n ≫ comparisonApp I M n =
      comparisonApp I M (n + 1) ≫ (system I M).stepMap n := by
  simpa only [standardSystem, system, SequentialInverseSystem.stepMap,
    SequentialInverseSystem.transitionMap, Functor.ofOpSequence_map_homOfLE_succ,
    Functor.ofOpSequence_obj]
    using comparisonApp_step I M n

/-- The stage comparisons assemble into a natural transformation of sequential inverse
systems. -/
@[stacks 0G9M "derived tensor-to-quotient natural transformation"]
noncomputable def comparisonNatTrans
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    standardSystem I M ⟶ system I M :=
  NatTrans.ofOpSequence (comparisonApp I M) (comparisonApp_naturality I M)

/-- The sequential pro-morphism represented by the canonical stage comparisons. -/
@[stacks 0G9M "derived tensor-to-quotient sequential pro-morphism"]
noncomputable def comparison
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    Pro.SequentialHom (standardSystem I M) (system I M) :=
  Pro.SequentialHom.ofNatTrans (comparisonNatTrans I M)

/-- For a bounded complex of finite modules over a Noetherian ring, the derived
tensor-to-quotient comparison admits a uniform shifted inverse. -/
@[stacks 0GA5]
theorem comparison_hasShiftInverse [IsNoetherianRing A]
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ)
    (hboundedBelow : ∃ a : ℤ, M.IsStrictlyGE a)
    (hboundedAbove : ∃ b : ℤ, M.IsStrictlyLE b)
    (hfinite : ∀ i : ℤ, Module.Finite A (M.X i)) :
    ∃ c : ℕ, ∃ β : (system I M).shift c ⟶ standardSystem I M,
      Pro.SequentialHom.IsShiftInverse (comparisonNatTrans I M) c β := sorry

/-- For a bounded complex of finite modules over a Noetherian ring, the canonical derived
tensor-to-quotient comparison is an isomorphism of pro-objects. -/
@[stacks 0G9M "derived tensor comparison with ideal-power quotient complexes"]
theorem comparison_isIso [IsNoetherianRing A]
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ)
    (hboundedBelow : ∃ a : ℤ, M.IsStrictlyGE a)
    (hboundedAbove : ∃ b : ℤ, M.IsStrictlyLE b)
    (hfinite : ∀ i : ℤ, Module.Finite A (M.X i)) :
    IsIso (comparison I M).toHom := by
  obtain ⟨c, β, hβ⟩ :=
    comparison_hasShiftInverse I M hboundedBelow hboundedAbove hfinite
  exact hβ.isIso

/-- The object formula for the quotient-complex inverse system. -/
@[simp, stacks 0G9M "object formula for the quotient-complex system"]
theorem system_obj (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (system I M).obj (op n) = stage I M n := rfl

/-- The successor map of the quotient-complex inverse system is `step`. -/
@[simp, stacks 0G9M "transition formula for the quotient-complex system"]
theorem system_stepMap (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (system I M).stepMap n = step I M n := by
  exact Functor.ofOpSequence_map_homOfLE_succ (step I M) n

/-- The object formula for the derived tensor inverse system. -/
@[simp, stacks 0G9M "object formula for the derived tensor system"]
theorem standardSystem_obj
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (standardSystem I M).obj (op n) = standardStage I M n := rfl

/-- The successor map of the derived tensor inverse system is `standardStep`. -/
@[simp, stacks 0G9M "transition formula for the derived tensor system"]
theorem standardSystem_stepMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (standardSystem I M).stepMap n = standardStep I M n := by
  exact Functor.ofOpSequence_map_homOfLE_succ (standardStep I M) n

/-- The component formula for the natural transformation underlying `comparison`. -/
@[simp, stacks 0G9M "component formula for the derived tensor comparison"]
theorem comparisonNatTrans_app
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (comparisonNatTrans I M).app (op n) = comparisonApp I M n := rfl

/-- The canonical comparison representative uses the identity reindexing. -/
@[simp, stacks 0G9M "identity reindexing of the derived tensor comparison"]
theorem comparison_reindex
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    (comparison I M).reindex = OrderHom.id := rfl

/-- The level map of the canonical comparison representative is `comparisonApp`. -/
@[simp, stacks 0G9M "level map of the derived tensor comparison"]
theorem comparison_hom_app
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (comparison I M).hom.app (op n) = comparisonApp I M n := rfl


end CategoryTheory.DerivedCategory.IdealPower.QuotientComplex
