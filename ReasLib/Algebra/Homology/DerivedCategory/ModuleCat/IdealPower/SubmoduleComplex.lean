module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Module.IdealPower.Submodule.Tensor
public import ReasLib.Algebra.Module.IdealPower.Submodule.Sequential
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor and ideal-power subcomplex systems

For a cochain complex `M` over a commutative ring `A`, this leaf owns the canonical
comparison

`(I ^ (n + 1))[0] ⊗ᴸ[A] M ⟶ I ^ (n + 1) M`.

The stage index is zero-based, so stage `n` uses the positive exponent `n + 1`.
The ordinary chain map is concrete: the only nonzero summand of the degree-zero
single complex is sent to the termwise ideal-power submodule by
`Ideal.PowerSubmodule.tensorMap`.

@stack 0G3N
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalCategory
open ComplexShape
open Opposite

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex

variable {A : Type u} [CommRing A]

/- The zero-based positive-exponent indexing is isolated in its own namespace so that the short
names `stage`, `step`, and `system` cannot be confused with the unshifted module stages. -/
namespace Positive

/-- The functor applying the positive adic stage `I ^ (n + 1)` termwise to cochain
complexes. -/
@[stacks 0G3N "positive ideal-power subcomplex functor"]
noncomputable abbrev complexFunctor (I : Ideal A) (n : ℕ) :
    CochainComplex (ModuleCat A) ℤ ⥤ CochainComplex (ModuleCat A) ℤ :=
  (Ideal.PowerSubmodule.functor I (n + 1)).mapHomologicalComplex (up ℤ)

/-- The positive ideal-power subcomplex `I ^ (n + 1) M`. -/
@[stacks 0G3N "positive ideal-power subcomplex"]
abbrev complex (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    CochainComplex (ModuleCat A) ℤ :=
  (complexFunctor I n).obj M

/-- The natural transition from exponent `n + 2` to exponent `n + 1` on adic
subcomplexes. -/
@[stacks 0G3N "positive ideal-power subcomplex transition"]
noncomputable abbrev complexStepNatTrans (I : Ideal A) (n : ℕ) :
    complexFunctor I (n + 1) ⟶ complexFunctor I n :=
  NatTrans.mapHomologicalComplex
    (Ideal.PowerSubmodule.inclusionNatTrans I (Nat.le_succ (n + 1))) (up ℤ)

/-- The transition `I ^ (n + 2) M ⟶ I ^ (n + 1) M`. -/
@[stacks 0G3N "positive ideal-power subcomplex stage transition"]
noncomputable abbrev complexStep
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    complex I M (n + 1) ⟶ complex I M n :=
  (complexStepNatTrans I n).app M

/-- The derived-category stage represented by `I ^ (n + 1) M`. -/
@[stacks 0G3N "positive ideal-power subcomplex derived stage"]
abbrev stage (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    DerivedCategory (ModuleCat A) :=
  DerivedCategory.Q.obj (complex I M n)

/-- The derived transition represented by the inclusion of consecutive adic
subcomplexes. -/
@[stacks 0G3N "positive ideal-power subcomplex derived transition"]
noncomputable abbrev step
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    stage I M (n + 1) ⟶ stage I M n :=
  DerivedCategory.Q.map (complexStep I M n)

/-- The sequential inverse system of positive ideal-power subcomplexes. -/
@[stacks 0G3N "positive ideal-power subcomplex derived system"]
noncomputable abbrev system
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    SequentialInverseSystem (DerivedCategory (ModuleCat A)) :=
  Functor.ofOpSequence (X := fun n ↦ stage I M n) (step I M)

/-- The degree-zero cochain complex on the regular-module stage `I ^ (n + 1)`. -/
@[stacks 0G3N "positive ideal-power regular single complex"]
abbrev singleStage (I : Ideal A) (n : ℕ) : CochainComplex (ModuleCat A) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).obj
    (Ideal.PowerSubmodule.positiveStageObj I (ModuleCat.of A A) n)

/-- The cochain map between consecutive degree-zero regular ideal-power stages. -/
@[stacks 0G3N "positive ideal-power regular single-complex transition"]
noncomputable abbrev singleStep (I : Ideal A) (n : ℕ) :
    singleStage I (n + 1) ⟶ singleStage I n :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).map
    (Ideal.PowerSubmodule.positiveStep I (ModuleCat.of A A) n)

/-- The standard derived tensor stage `(I ^ (n + 1))[0] ⊗ᴸ[A] M`. -/
@[stacks 0G3N "positive ideal-power standard derived tensor stage"]
noncomputable abbrev standardStage
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    DerivedCategory (ModuleCat A) :=
  (DerivedTensor.Bifunctor.rightFunctor (DerivedCategory.Q.obj M)).obj
    (DerivedCategory.Q.obj (singleStage I n))

/-- The standard derived tensor transition induced by the regular ideal-power
inclusion. -/
@[stacks 0G3N "positive ideal-power standard derived tensor transition"]
noncomputable def standardStep
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    standardStage I M (n + 1) ⟶ standardStage I M n :=
  (DerivedTensor.Bifunctor.rightFunctor (DerivedCategory.Q.obj M)).map
    (DerivedCategory.Q.map (singleStep I n))

/-- The standard sequential system `((I ^ (n + 1))[0] ⊗ᴸ[A] M)ₙ`. -/
@[stacks 0G3N "positive ideal-power standard derived tensor system"]
noncomputable def standardSystem
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    SequentialInverseSystem (DerivedCategory (ModuleCat A)) :=
  Functor.ofOpSequence (X := fun n ↦ standardStage I M n) (standardStep I M)

/-- The multiplication map on the unique surviving degree-zero tensor summand. -/
@[stacks 0G3N "ideal-power tensor surviving summand map"]
noncomputable def termMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i : ℤ) :
    ((curriedTensor (ModuleCat A)).obj ((singleStage I n).X 0)).obj (M.X i) ⟶
      (complex I M n).X i :=
  ((HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ)
      (Ideal.PowerSubmodule.positiveStageObj I (ModuleCat.of A A) n)).hom ⊗ₘ
        𝟙 (M.X i)) ≫
    Ideal.PowerSubmodule.tensorMap I (n + 1) (M.X i)

/-- The surviving summand map transported along equality of the module degree. -/
@[stacks 0G3N "transported ideal-power tensor summand map"]
noncomputable def zeroSummandMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ)
    {q i : ℤ} (hqi : q = i) :
    ((curriedTensor (ModuleCat A)).obj ((singleStage I n).X 0)).obj (M.X q) ⟶
      (complex I M n).X i :=
  eqToHom
      (congrArg
        (fun k ↦ ((curriedTensor (ModuleCat A)).obj ((singleStage I n).X 0)).obj (M.X k))
        hqi) ≫
    termMap I M n i

/-- The summand map defining ordinary tensor multiplication; all summands away from
degree zero in the single complex are zero. -/
@[stacks 0G3N "ideal-power tensor summand map"]
noncomputable def summandMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i p q : ℤ)
    (h : (up ℤ).π (up ℤ) (up ℤ) (p, q) = i) :
    ((curriedTensor (ModuleCat A)).obj ((singleStage I n).X p)).obj (M.X q) ⟶
      (complex I M n).X i :=
  dite (p = 0)
    (fun hp ↦
      eqToHom
          (congrArg
            (fun k ↦ ((curriedTensor (ModuleCat A)).obj ((singleStage I n).X k)).obj (M.X q))
            hp) ≫
        zeroSummandMap I M n
          (HomologicalComplex₂.ZeroColumn.index_eq hp h))
    (fun _ ↦ 0)

/-- The degreewise component of ordinary tensor multiplication into the adic
subcomplex. -/
@[stacks 0G3N "ideal-power tensor-complex component"]
noncomputable def tensorComponent
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i : ℤ) :
    (HomologicalComplex.tensorObj (singleStage I n) M).X i ⟶
      (complex I M n).X i :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := singleStage I n) (K₂ := M)
    (F := curriedTensor (ModuleCat A)) (c := up ℤ)
    (A := (complex I M n).X i) (j := i) (summandMap I M n i)

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication on the surviving summand is natural for the differential of `M`. -/
theorem termMap_comm (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i j : ℤ) :
    termMap I M n i ≫ (complex I M n).d i j =
      ((curriedTensor (ModuleCat A)).obj ((singleStage I n).X 0)).map (M.d i j) ≫
        termMap I M n j := by
  have hd : (complex I M n).d i j =
      Ideal.PowerSubmodule.mapObj I (M.d i j) (n + 1) := rfl
  dsimp only [termMap]
  erw [Category.assoc, hd, ← Ideal.PowerSubmodule.tensorMap_naturality]
  simpa only [tensorHom_id, Category.assoc, singleStage,
    CochainComplex.singleFunctor, CochainComplex.singleFunctors,
    complex, complexFunctor, Functor.mapHomologicalComplex_obj_X,
    Ideal.PowerSubmodule.functor, Ideal.PowerSubmodule.positiveStageObj,
    tensorLeft, curriedTensor_obj_obj, curriedTensor_obj_map] using
    (congrArg (fun f ↦ f ≫ Ideal.PowerSubmodule.tensorMap I (n + 1) (M.X j))
      (whisker_exchange
        (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ)
          (Ideal.PowerSubmodule.positiveStageObj I (ModuleCat.of A A) n)).hom (M.d i j))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise tensor multiplication components commute with the cochain
differential. -/
@[stacks 0G3N "differential compatibility of ideal-power tensor multiplication"]
theorem tensorComponent_comm
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ)
    (i j : ℤ) (hij : (up ℤ).Rel i j) :
    tensorComponent I M n i ≫ (complex I M n).d i j =
      (HomologicalComplex.tensorObj (singleStage I n) M).d i j ≫
        tensorComponent I M n j := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  by_cases hp : p = 0
  · subst p
    have hqi := HomologicalComplex₂.ZeroColumn.index_eq rfl h
    subst q
    simp only [tensorComponent, ← Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
    rw [HomologicalComplex.mapBifunctor.d_eq]
    simp only [Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
      HomologicalComplex.mapBifunctor.ι_D₂, Preadditive.add_comp]
    rw [HomologicalComplex.mapBifunctor.d₁_eq' (singleStage I n) M
        (curriedTensor (ModuleCat A)) (up ℤ) (show (up ℤ).Rel 0 1 from rfl) i j,
      HomologicalComplex.mapBifunctor.d₂_eq (singleStage I n) M
        (curriedTensor (ModuleCat A)) (up ℤ) 0 hij j (Int.zero_add j)]
    simp only [show (singleStage I n).d 0 1 = 0 from rfl,
      Functor.map_zero, NatTrans.app_zero, zero_comp, smul_zero, zero_add,
      show ComplexShape.ε₂ (up ℤ) (up ℤ) (up ℤ) (0, i) = 1 from rfl, one_smul]
    simp only [Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
    simpa [summandMap, zeroSummandMap] using termMap_comm I M n i j
  · exact ((tensorRight (M.X q)).map_isZero
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0
        (Ideal.PowerSubmodule.positiveStageObj I (ModuleCat.of A A) n) p hp)).eq_of_src _ _

/-- The concrete chain map from ordinary tensor totalization to the ideal-power
subcomplex. -/
@[stacks 0G3N "ordinary tensor comparison with ideal-power subcomplex"]
noncomputable def tensorMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    HomologicalComplex.tensorObj (singleStage I n) M ⟶ complex I M n where
  f i := tensorComponent I M n i
  comm' i j hij := tensorComponent_comm I M n i j hij

/-- The degree-`i` component of `tensorMap` is `tensorComponent`. -/
@[simp, stacks 0G3N "component formula for ideal-power tensor comparison"]
theorem tensorMap_f
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) (i : ℤ) :
    (tensorMap I M n).f i = tensorComponent I M n i := by
  rfl

/-- The canonical stage comparison from derived tensor to the ideal-power
subcomplex. -/
@[stacks 0G3N "derived tensor comparison with ideal-power subcomplex"]
noncomputable def comparisonApp
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    standardStage I M n ⟶ stage I M n :=
  DerivedTensor.Bifunctor.counitAppOfQ (singleStage I n) M ≫
    DerivedCategory.Q.map (tensorMap I M n)

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication on the surviving summand commutes with consecutive adic inclusions. -/
theorem termMap_step (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ)
    (n : ℕ) (i : ℤ) :
    ((curriedTensor (ModuleCat A)).map ((singleStep I n).f 0)).app (M.X i) ≫
        termMap I M n i =
      termMap I M (n + 1) i ≫ (complexStep I M n).f i := by
  have hs : (singleStep I n).f 0 ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ)
        (Ideal.PowerSubmodule.positiveStageObj I (ModuleCat.of A A) n)).hom =
      (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ)
        (Ideal.PowerSubmodule.positiveStageObj I (ModuleCat.of A A) (n + 1))).hom ≫
      Ideal.PowerSubmodule.positiveStep I (ModuleCat.of A A) n := by
    simp only [singleStep, CochainComplex.singleFunctor, CochainComplex.singleFunctors,
      HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  dsimp only [termMap]
  simp only [curriedTensor_map_app, tensorHom_id]
  rw [← comp_whiskerRight_assoc, hs, comp_whiskerRight_assoc]
  exact congrArg
    (fun f ↦ (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ)
      (Ideal.PowerSubmodule.positiveStageObj I (ModuleCat.of A A) (n + 1))).hom ▷
        M.X i ≫ f)
    (Ideal.PowerSubmodule.tensorMap_inclusion I (M.X i) (Nat.le_succ (n + 1)))

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary tensor multiplication commutes with consecutive adic inclusions. -/
theorem tensorMap_step (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    HomologicalComplex.tensorHom (singleStep I n) (𝟙 M) ≫ tensorMap I M n =
      tensorMap I M (n + 1) ≫ complexStep I M n := by
  ext i : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  by_cases hp : p = 0
  · subst p
    have hqi := HomologicalComplex₂.ZeroColumn.index_eq rfl h
    subst q
    simp only [HomologicalComplex.comp_f, ← Category.assoc,
      HomologicalComplex.ι_mapBifunctorMap]
    simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id, Category.assoc, tensorMap_f, tensorComponent,
      HomologicalComplex.ι_mapBifunctorDesc]
    simpa [summandMap, zeroSummandMap, CategoryTheory.Functor.map_id] using termMap_step I M n i
  · exact ((tensorRight (M.X q)).map_isZero
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0
        (Ideal.PowerSubmodule.positiveStageObj I (ModuleCat.of A A) (n + 1)) p hp)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- Consecutive stage comparisons commute with the explicit ideal-power
transitions. -/
@[stacks 0G3N "transition compatibility of ideal-power derived tensor comparison"]
theorem comparisonApp_step
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    standardStep I M n ≫ comparisonApp I M n =
      comparisonApp I M (n + 1) ≫ step I M n := by
  let α : (DerivedCategory.Q.prod DerivedCategory.Q) ⋙
      DerivedTensor.Bifunctor.functor (C := ModuleCat A) ⟶
      MonoidalCategory.tensor (CochainComplex (ModuleCat A) ℤ) ⋙ DerivedCategory.Q :=
    Functor.whiskerRight
        (DerivedTensor.Bifunctor.complexLocalizationIso (C := ModuleCat A)).inv
        DerivedTensor.Bifunctor.functor ≫
      Functor.whiskerLeft DerivedTensor.Bifunctor.complexQuotient
        DerivedTensor.Bifunctor.counit ≫
      (DerivedTensor.Bifunctor.complexSourceIso (C := ModuleCat A)).hom
  have happ (P Q : CochainComplex (ModuleCat A) ℤ) :
      α.app (P, Q) = DerivedTensor.Bifunctor.counitAppOfQ P Q := by
    simp only [α, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      DerivedTensor.Bifunctor.complexSourceIso_app]
    rfl
  have h := α.naturality (Prod.mkHom (singleStep I n) (𝟙 M))
  rw [happ, happ] at h
  simp only [Functor.comp_map, Functor.prod_map, MonoidalCategory.tensor_map] at h
  erw [CategoryTheory.Functor.map_id] at h
  change standardStep I M n ≫ DerivedTensor.Bifunctor.counitAppOfQ (singleStage I n) M =
    DerivedTensor.Bifunctor.counitAppOfQ (singleStage I (n + 1)) M ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom (singleStep I n) (𝟙 M)) at h
  dsimp only [comparisonApp, step]
  rw [← Category.assoc, h, Category.assoc, ← DerivedCategory.Q.map_comp,
    tensorMap_step, DerivedCategory.Q.map_comp]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The stage comparisons are natural for the two sequential inverse systems. -/
@[stacks 0G3N "naturality of ideal-power derived tensor comparison"]
theorem comparisonApp_naturality
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (standardSystem I M).stepMap n ≫ comparisonApp I M n =
      comparisonApp I M (n + 1) ≫ (system I M).stepMap n := by
  simpa only [standardSystem, system, SequentialInverseSystem.stepMap,
    Functor.ofOpSequence_map_homOfLE_succ] using comparisonApp_step I M n

/-- The derived tensor comparisons assembled into a natural transformation of
sequential inverse systems. -/
@[stacks 0G3N "ideal-power derived tensor comparison natural transformation"]
noncomputable def comparisonNatTrans
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    standardSystem I M ⟶ system I M :=
  NatTrans.ofOpSequence (comparisonApp I M) (comparisonApp_naturality I M)

/-- The sequential pro-morphism represented by the canonical stage comparisons. -/
@[stacks 0G3N "ideal-power derived tensor sequential pro-morphism"]
noncomputable def comparison
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    Pro.SequentialHom (standardSystem I M) (system I M) :=
  Pro.SequentialHom.ofNatTrans (comparisonNatTrans I M)

/-- Lemma 15.102.6: for a bounded complex of finite modules over a Noetherian ring,
the canonical derived tensor comparison with its positive ideal-power subcomplexes
is an isomorphism of pro-objects. -/
@[stacks 0G3N "Lemma 15.102.6"]
theorem comparison_isIso [IsNoetherianRing A]
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ)
    (hboundedBelow : ∃ a : ℤ, M.IsStrictlyGE a)
    (hboundedAbove : ∃ b : ℤ, M.IsStrictlyLE b)
    (hfinite : ∀ i : ℤ, Module.Finite A (M.X i)) :
    IsIso (comparison I M).toHom := sorry

/-- The object formula for the ideal-power subcomplex system. -/
@[simp, stacks 0G3N "object formula for ideal-power subcomplex system"]
theorem system_obj
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (system I M).obj (op n) = stage I M n := by
  rfl

/-- The transition formula for the ideal-power subcomplex system. -/
@[simp, stacks 0G3N "transition formula for ideal-power subcomplex system"]
theorem system_stepMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (system I M).stepMap n = step I M n := by
  exact Functor.ofOpSequence_map_homOfLE_succ (step I M) n

/-- The object formula for the standard derived tensor system. -/
@[simp, stacks 0G3N "object formula for ideal-power standard tensor system"]
theorem standardSystem_obj
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (standardSystem I M).obj (op n) = standardStage I M n := by
  rfl

/-- The transition formula for the standard derived tensor system. -/
@[simp, stacks 0G3N "transition formula for ideal-power standard tensor system"]
theorem standardSystem_stepMap
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (standardSystem I M).stepMap n = standardStep I M n := by
  exact Functor.ofOpSequence_map_homOfLE_succ (standardStep I M) n

/-- The component formula for the comparison natural transformation. -/
@[simp, stacks 0G3N "component formula for ideal-power derived tensor comparison"]
theorem comparisonNatTrans_app
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (comparisonNatTrans I M).app (op n) = comparisonApp I M n := by
  rfl

/-- The canonical comparison representative uses identity reindexing. -/
@[simp, stacks 0G3N "identity reindexing of ideal-power derived tensor comparison"]
theorem comparison_reindex
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    (comparison I M).reindex = OrderHom.id := by
  rfl

/-- The level map of the canonical comparison representative is `comparisonApp`. -/
@[simp, stacks 0G3N "level map of ideal-power derived tensor comparison"]
theorem comparison_hom_app
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    (comparison I M).hom.app (op n) = comparisonApp I M n := by
  rfl

end Positive

end CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex
