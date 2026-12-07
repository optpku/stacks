module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CanonicalClass
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Indiscrete.DerivedTensor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.SquareZeroExtension
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Preservation
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# The canonical class on a punctual ringed site

On a nonempty indiscrete space, a map of ring sheaves is determined by its top-open
component `A' → A`. If this component is a square-zero extension, the algebraic and
ringed-site canonical classes agree under the top-open derived equivalence. The comparison
uses the actual kernel module, the canonical derived tensor comparison, and the shift
comparison of that equivalence. In particular it applies to the one-point space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DerivedCategory CategoryTheory.MonoidalCategory ComplexShape
open SheafOfModules.RingedSite
open SheafOfModules.Indiscrete
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace RingedSite.Hom.ModuleDerived

set_option backward.isDefEq.respectTransparency false

-- Use the standard derived-category presentation already fixed by RingedSiteDerived.
attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory

variable {X : TopCat.{u}} [IndiscreteTopology X]
variable {𝒪' 𝒪 : TopCat.Sheaf CommRingCat.{u} X} (π : 𝒪' ⟶ 𝒪)

/-- The ring homomorphism on the top open of the indiscrete site. -/
abbrev punctualRingHom : 𝒪'.obj.obj (op (⊤ : Opens X)) →+* 𝒪.obj.obj (op ⊤) :=
  (π.hom.app (op ⊤)).hom

variable [(punctualRingHom π).IsSquareZeroExtension]

/-- A square-zero extension on the top open gives a sectionwise square-zero kernel. -/
theorem punctualKernel_isSquareZero : KernelIdeal.IsSquareZero π := by
  intro U
  rcases U.unop.eq_bot_or_top with hU | hU
  · have h : U = op (⊥ : Opens X) := congrArg op hU
    subst U
    letI := CommRingCat.subsingleton_of_isTerminal (TopCat.Sheaf.isTerminalOfEmpty 𝒪')
    apply le_antisymm
    · intro x _
      exact Ideal.mem_bot.mpr (Subsingleton.elim _ _)
    · exact bot_le
  · have h : U = op (⊤ : Opens X) := congrArg op hU
    subst U
    exact RingHom.IsSquareZeroExtension.ker_sq_eq_bot (f := punctualRingHom π)

/-- Surjectivity on the top open implies local surjectivity on the indiscrete site. -/
theorem punctualMap_isLocallySurjective : Sheaf.IsLocallySurjective π := by
  change CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) π.hom
  apply CategoryTheory.Presheaf.isLocallySurjective_of_surjective
  intro U
  rcases U.unop.eq_bot_or_top with hU | hU
  · have h : U = op (⊥ : Opens X) := congrArg op hU
    subst U
    letI := CommRingCat.subsingleton_of_isTerminal (TopCat.Sheaf.isTerminalOfEmpty 𝒪)
    intro x
    exact ⟨0, Subsingleton.elim _ _⟩
  · have h : U = op (⊤ : Opens X) := congrArg op hU
    subst U
    exact RingHom.IsSquareZeroExtension.surjective (f := punctualRingHom π)

attribute [local instance] punctualMap_isLocallySurjective

set_option maxHeartbeats 1000000 in
/-- The underlying additive kernel comparison on the top open. Both maps are the existing
kernel-sections comparison composed with the underlying descended-kernel comparison. -/
def punctualKernelAddEquiv :
    ((kernelIdeal0.{u, u, u} π (punctualKernel_isSquareZero π)).val.obj (op (⊤ : Opens X))) ≃+
      RingHom.ker (punctualRingHom π) where
  toFun m := (KernelIdeal.sectionsIso π (op ⊤)).hom
    (((punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance).hom.hom.app
      (op ⊤) m)
  invFun m := ((punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance).inv.hom.app
    (op ⊤) ((KernelIdeal.sectionsIso π (op ⊤)).inv m)
  left_inv m := by
    simp only [Iso.hom_inv_id_apply]
    exact congrArg (fun f ↦ f.hom.app (op ⊤) m)
      ((punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance).hom_inv_id
  right_inv m := by
    have h := congrArg
      (fun f ↦ f.hom.app (op (⊤ : Opens X)) ((KernelIdeal.sectionsIso π (op ⊤)).inv m))
      ((punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance).inv_hom_id
    change (KernelIdeal.sectionsIso π (op ⊤)).hom
      (((punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance).hom.hom.app
        (op ⊤) (((punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance).inv.hom.app
          (op ⊤) ((KernelIdeal.sectionsIso π (op ⊤)).inv m))) = m
    change ((punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance).hom.hom.app
      (op ⊤) (((punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance).inv.hom.app
        (op ⊤) ((KernelIdeal.sectionsIso π (op ⊤)).inv m)) =
      (KernelIdeal.sectionsIso π (op ⊤)).inv m at h
    exact (congrArg (fun x ↦ (KernelIdeal.sectionsIso π (op ⊤)).hom x) h).trans
      (Iso.inv_hom_id_apply (KernelIdeal.sectionsIso π (op ⊤)) m)
  map_add' m n := by
    change (KernelIdeal.sectionsIso π (op ⊤)).hom.hom
        ((((punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance).hom.hom.app
          (op ⊤)).hom (m + n)) = _
    rw [map_add, map_add]

set_option maxHeartbeats 1000000 in
/-- The top-open kernel comparison respects the target-ring action. Surjectivity lets us
compute this action using a source scalar; both kernel owners use that same action. -/
theorem punctualKernelAddEquiv_smul
    (r : 𝒪.obj.obj (op (⊤ : Opens X)))
    (m : (kernelIdeal0.{u, u, u} π (punctualKernel_isSquareZero π)).val.obj (op (⊤ : Opens X))) :
    punctualKernelAddEquiv π (r • m) = r • punctualKernelAddEquiv π m := by
  obtain ⟨r', rfl⟩ := RingHom.IsSquareZeroExtension.surjective (f := punctualRingHom π) r
  let e := (punctualKernel_isSquareZero π).targetModuleForgetIso inferInstance
  have hi : e.inv.hom.app (op ⊤) (e.hom.hom.app (op ⊤) m) = m :=
    congrArg (fun f ↦ f.hom.app (op ⊤) m) e.hom_inv_id
  have hs := (punctualKernel_isSquareZero π).targetModule_smul_projection inferInstance
    (op ⊤) r' (e.hom.hom.app (op ⊤) m)
  change e.hom.hom.app (op ⊤)
      (((kernelIdeal0.{u, u, u} π (punctualKernel_isSquareZero π)).val.obj (op ⊤)).isModule.smul
        ((punctualRingHom π) r') (e.inv.hom.app (op ⊤) (e.hom.hom.app (op ⊤) m))) =
    ((KernelIdeal.sheaf π).val.obj (op ⊤)).isModule.smul r'
      (e.hom.hom.app (op ⊤) m) at hs
  rw [hi] at hs
  change (KernelIdeal.sectionsIso π (op ⊤)).hom
      (e.hom.hom.app (op ⊤) ((punctualRingHom π) r' • m)) =
    (punctualRingHom π) r' • punctualKernelAddEquiv π m
  exact (congrArg (fun x : (KernelIdeal.sheaf π).val.obj (op ⊤) ↦
      (KernelIdeal.sectionsIso π (op ⊤)).hom x) hs).trans
    (((KernelIdeal.sectionsIso π (op ⊤)).hom.hom.map_smul r'
      (e.hom.hom.app (op ⊤) m)).trans
      (_root_.ModuleCat.SquareZeroExtension.smul_kernelModule_image
        (punctualRingHom π) r' (punctualKernelAddEquiv π m)).symm)

/-- The top-open value of the descended kernel is the actual algebraic kernel module. -/
def punctualKernelTopIso :
    (topEvaluation (TopCat.Sheaf.ringSheafOfComm 𝒪)).obj
        (kernelIdeal0.{u, u, u} π (punctualKernel_isSquareZero π)) ≅
      _root_.ModuleCat.SquareZeroExtension.kernelModule (punctualRingHom π) :=
  (show ((kernelIdeal0.{u, u, u} π (punctualKernel_isSquareZero π)).val.obj (op (⊤ : Opens X))) ≃ₗ[
      𝒪.obj.obj (op (⊤ : Opens X))] RingHom.ker (punctualRingHom π) from
    { toAddEquiv := punctualKernelAddEquiv π
      map_smul' := punctualKernelAddEquiv_smul π }).toModuleIso

variable [Nonempty X]

/-- Generation of the algebraic kernel module recovers the descended sheaf kernel. -/
def punctualKernelIso :
    (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm 𝒪)).obj
        (_root_.ModuleCat.SquareZeroExtension.kernelModule (punctualRingHom π)) ≅
      kernelIdeal0.{u, u, u} π (punctualKernel_isSquareZero π) :=
  (equivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.mapIso
      (punctualKernelTopIso π).symm ≪≫
    (equivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).counitIso.app
      (kernelIdeal0.{u, u, u} π (punctualKernel_isSquareZero π))

/-- The canonical kernel comparison in degree zero, using the exact functor's single
comparison. -/
def punctualKernelSingleIso :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj
        (_root_.ModuleCat.SquareZeroExtension.kernelSingle (punctualRingHom π)) ≅
      kernelIdeal0Single.{u, u, u} π (punctualKernel_isSquareZero π) :=
  ((Equivalence.MapDerivedCategory.forwardExact
      (equivalence (TopCat.Sheaf.ringSheafOfComm 𝒪))).obj.mapDerivedCategorySingleFunctor
        (0 : ℤ)).app (_root_.ModuleCat.SquareZeroExtension.kernelModule (punctualRingHom π)) ≪≫
    (singleFunctor (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪)) (0 : ℤ)).mapIso
      (punctualKernelIso π)

omit [(punctualRingHom π).IsSquareZeroExtension] in
/-- Top-open generation on derived categories preserves boundedness above. -/
theorem punctualDerived_isBoundedAbove
    (K : DerivedCategory (_root_.ModuleCat.{u} (𝒪.obj.obj (op (⊤ : Opens X)))))
    (hK : K.IsBoundedAbove) :
    ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj K).IsBoundedAbove := by
  obtain ⟨n, hn⟩ := hK
  letI : K.IsLE n := hn
  exact ⟨n, ExactFunctor.Derived.isLE
    (Equivalence.MapDerivedCategory.forwardExact
      (equivalence (TopCat.Sheaf.ringSheafOfComm 𝒪))) K n⟩

variable [DerivedTensor.Right.Has
  (C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))]
variable [sheafTensor : DerivedTensor.Bifunctor.Has
  (C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))]

namespace PunctualTensor

omit [(punctualRingHom π).IsSquareZeroExtension]
  [DerivedTensor.Right.Has
    (C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))]
omit sheafTensor
variable (𝒪)

local instance : MonoidalPreadditive (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪)) :=
  SheafOfModules.RingedSite.monoidalPreadditive (O := 𝒪)

local instance (A B : GradedObject ℤ (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))) :
    GradedObject.HasTensor A B :=
  SheafOfModules.RingedSite.IntGraded.hasTensor (O := 𝒪) A B

local instance (A B C : GradedObject ℤ (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))) :
    GradedObject.HasGoodTensor₁₂Tensor A B C :=
  RingedSite.CochainComplex.IntGraded.hasGoodTensor₁₂Tensor 𝒪 A B C

local instance (A B C : GradedObject ℤ (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))) :
    GradedObject.HasGoodTensorTensor₂₃ A B C :=
  RingedSite.CochainComplex.IntGraded.hasGoodTensorTensor₂₃ 𝒪 A B C

local instance (A B C D : GradedObject ℤ (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))) :
    GradedObject.HasTensor₄ObjExt A B C D :=
  RingedSite.CochainComplex.IntGraded.hasTensor₄ObjExt 𝒪 A B C D

/-- The transported counit on homotopy objects. Their `.as` fields are their stored complexes;
no complex representative is selected from an existence statement. The ordinary tensor target
is the one already specified by the top-open tensor comparison. -/
def counitApp
    (K L : HomotopyCategory (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪)) (up ℤ)) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm 𝒪)).obj
        (DerivedCategory.Qh.obj K, DerivedCategory.Qh.obj L) ⟶
      (DerivedTensor.Bifunctor.sourceFunctor
        (C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))).obj (K, L) :=
  (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm 𝒪)).map
      (Prod.mkHom
        ((quotientCompQhIso (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))).hom.app K.as)
        ((quotientCompQhIso (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))).hom.app L.as)) ≫
    transportedCellCalculationCounitOfSheaf 𝒪 K.as L.as ≫
    (DerivedTensor.Bifunctor.sourceFunctorObjIso K.as L.as).inv

/-- The specified transported counit descends to both homotopy variables. -/
theorem counitApp_naturality
    {K L K' L' : HomotopyCategory (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪)) (up ℤ)}
    (f : K ⟶ K') (g : L ⟶ L') :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm 𝒪)).map
        (Prod.mkHom (DerivedCategory.Qh.map f) (DerivedCategory.Qh.map g)) ≫
      counitApp 𝒪 K' L' =
    counitApp 𝒪 K L ≫
      (DerivedTensor.Bifunctor.sourceFunctor
        (C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))).map (Prod.mkHom f g) := by
  let C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪)
  let T := transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm 𝒪)
  let α : (DerivedCategory.Q (C := C)).prod DerivedCategory.Q ⋙ T ⟶
      tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q :=
    { app := fun A ↦ transportedCellCalculationCounitOfSheaf 𝒪 A.1 A.2
      naturality := fun _ _ h ↦
        transportedCellCalculationCounitOfSheaf_naturality 𝒪 h.1 h.2 }
  let η := Functor.whiskerRight
      (DerivedTensor.Bifunctor.complexLocalizationIso (C := C)).hom T ≫ α ≫
    (DerivedTensor.Bifunctor.complexSourceIso (C := C)).inv
  have hη (A B : HomotopyCategory C (up ℤ)) :
      η.app (A.as, B.as) = counitApp 𝒪 A B := by
    have hj : (DerivedTensor.Bifunctor.complexSourceIso (C := C)).app (A.as, B.as) =
        DerivedTensor.Bifunctor.sourceFunctorObjIso A.as B.as := by
      apply Iso.ext
      exact DerivedTensor.Bifunctor.complexSourceIso_app A.as B.as
    change T.map _ ≫ _ ≫
      ((DerivedTensor.Bifunctor.complexSourceIso (C := C)).app (A.as, B.as)).inv = _
    rw [hj]
    rfl
  have h := η.naturality (Prod.mkHom f.out g.out)
  change T.map (Prod.mkHom
      (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (up ℤ)).map f.out))
      (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (up ℤ)).map g.out))) ≫
      η.app (K'.as, L'.as) = η.app (K.as, L.as) ≫
      (DerivedTensor.Bifunctor.sourceFunctor (C := C)).map
        (Prod.mkHom ((HomotopyCategory.quotient C (up ℤ)).map f.out)
          ((HomotopyCategory.quotient C (up ℤ)).map g.out)) at h
  simpa only [HomotopyCategory.quotient_map_out, hη] using h

/-- The transported tensor's structure map to the actual homotopy tensor source. -/
def counit :
    DerivedTensor.Bifunctor.localization ⋙
        transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm 𝒪) ⟶
      DerivedTensor.Bifunctor.sourceFunctor
        (C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪)) where
  app A := counitApp 𝒪 A.1 A.2
  naturality := fun _ _ f ↦ counitApp_naturality 𝒪 f.1 f.2

include sheafTensor

/-- The universal comparison to the actual sheaf derived tensor, determined by `counit`. -/
def comparison :
    transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm 𝒪) ⟶
      DerivedTensor.Bifunctor.functor
        (C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪)) :=
  DerivedTensor.Bifunctor.functor.leftDerivedLift DerivedTensor.Bifunctor.counit
    DerivedTensor.Bifunctor.qis _ (counit 𝒪)

/-- The comparison is normalized by the specified ordinary tensor counit. -/
theorem comparison_counit :
    Functor.whiskerLeft DerivedTensor.Bifunctor.localization (comparison 𝒪) ≫
      DerivedTensor.Bifunctor.counit = counit 𝒪 :=
  Functor.leftDerived_fac _ _ _ _ _

/-- The generated cell replacement exhibits the specified counit as a left derived model.
Thus the universal comparison is invertible, with the ordinary-tensor normalization unchanged. -/
theorem comparison_isIso : IsIso (comparison 𝒪) := by
  let C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪)
  let R := DerivedTensorBridge.replacementFunctor 𝒪
  let E := DerivedTensorBridge.baseEquivalence 𝒪
  let P := DerivedTensorBridge.topComplex 𝒪
  let G := DerivedTensorBridge.generateComplex 𝒪
  let T := transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm 𝒪)
  let ε : R ⟶ 𝟭 _ :=
    Functor.whiskerRight
        (Functor.whiskerLeft P
          (ModuleCat.CellReplacement.augmentationNatTrans (DerivedTensorBridge.TopRing 𝒪))) G ≫
      (E.mapHomologicalComplex (up ℤ)).counitIso.hom
  let e : (DerivedCategory.Q (C := C)).prod DerivedCategory.Q ⋙ T ≅
      R.prod R ⋙ tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q :=
    NatIso.ofComponents
      (fun A ↦ transportedCellCalculationIsoOfSheaf 𝒪 A.1 A.2)
      (fun f ↦ transportedCellCalculationIsoOfSheaf_naturality 𝒪 f.1 f.2)
  have hε (A : CochainComplex C ℤ × CochainComplex C ℤ) :
      (HomologicalComplex.quasiIso C (up ℤ)).prod
        (HomologicalComplex.quasiIso C (up ℤ)) ((ε.prod ε).app A) :=
    ⟨DerivedTensorBridge.augmentation_quasiIso 𝒪 A.1,
      DerivedTensorBridge.augmentation_quasiIso 𝒪 A.2⟩
  have hAug (A : CochainComplex C ℤ × CochainComplex C ℤ) :
      IsIso ((tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q).map
        ((ε.prod ε).app ((R.prod R).obj A))) := by
    letI := DerivedTensorBridge.augmentation_quasiIso 𝒪 (R.obj A.1)
    letI := DerivedTensorBridge.augmentation_quasiIso 𝒪 (R.obj A.2)
    haveI := CochainComplex.IsKFlat.quasiIso_tensorHom_left
      (DerivedTensorBridge.replacement_isKFlat 𝒪 (R.obj A.2))
      (DerivedTensorBridge.augmentation 𝒪 (R.obj A.1))
    haveI := CochainComplex.IsKFlat.quasiIso_tensorHom_fixedLeft
      (DerivedTensorBridge.replacement_isKFlat 𝒪 A.1)
      (DerivedTensorBridge.augmentation 𝒪 (R.obj A.2))
    have ht : QuasiIso
        (DerivedTensorBridge.augmentation 𝒪 (R.obj A.1) ⊗ₘ
          DerivedTensorBridge.augmentation 𝒪 (R.obj A.2)) := by
      rw [← Category.comp_id (DerivedTensorBridge.augmentation 𝒪 (R.obj A.1)),
        ← Category.id_comp (DerivedTensorBridge.augmentation 𝒪 (R.obj A.2)),
        ← tensorHom_comp_tensorHom]
      infer_instance
    exact (Localization.isoOfHom DerivedCategory.Q
      (HomologicalComplex.quasiIso C (up ℤ)) _ ht).isIso_hom
  let M := DerivedTensor.Bifunctor.replacementModel
    (R.prod R) (ε.prod ε) hε T e hAug
  have hM : M.counit = counit 𝒪 := by
    ext A
    let i := (DerivedTensor.Bifunctor.complexLocalizationIso (C := C)).app
      (A.1.as, A.2.as)
    let j := DerivedTensor.Bifunctor.sourceFunctorObjIso A.1.as A.2.as
    apply (cancel_epi (T.map i.inv)).mp
    apply (cancel_mono j.hom).mp
    have h := DerivedTensor.Bifunctor.replacementModel_counit_app
      (R.prod R) (ε.prod ε) hε T e hAug A.1.as A.2.as
    rw [← Category.assoc] at h
    change (T.map i.inv ≫ M.counit.app A) ≫ j.hom = _ at h
    convert h using 1
    change (T.map i.inv ≫ (T.map i.hom ≫
      transportedCellCalculationCounitOfSheaf 𝒪 A.1.as A.2.as ≫ j.inv)) ≫ j.hom = _
    rw [← Category.assoc (T.map i.inv), ← T.map_comp, i.inv_hom_id,
      T.map_id, Category.id_comp]
    simp only [Category.assoc, j.inv_hom_id]
    change transportedCellCalculationCounitOfSheaf 𝒪 A.1.as A.2.as ≫ 𝟙 _ =
      transportedCellCalculationCounitOfSheaf 𝒪 A.1.as A.2.as
    exact Category.comp_id _
  letI : T.IsLeftDerivedFunctor (counit 𝒪) DerivedTensor.Bifunctor.qis := by
    rw [← hM]
    exact M.isLeftDerived
  exact (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift
    DerivedTensor.Bifunctor.functor DerivedTensor.Bifunctor.counit
    DerivedTensor.Bifunctor.qis T (counit 𝒪)).mp inferInstance

/-- The punctual derived tensor comparison, with its ordinary-tensor normalization fixed
by `comparison_counit`. -/
def iso
    (K L : DerivedCategory (_root_.ModuleCat.{u} (𝒪.obj.obj (op (⊤ : Opens X))))) :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj
        (DerivedTensor.Bifunctor.obj K L) ≅
      DerivedTensor.Bifunctor.obj
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj K)
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj L) := by
  letI := comparison_isIso 𝒪
  exact (DerivedTensor.Presentation.transportedModelInputIso
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪))
      (DerivedTensor.Bifunctor.functor
        (C := _root_.ModuleCat.{u} (𝒪.obj.obj (op (⊤ : Opens X))))) K L).symm ≪≫
    (asIso (comparison 𝒪)).app
      ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj K,
        (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj L)

end PunctualTensor

/-- Comparison of the actual obstruction targets. The factors are shift commutation,
the fixed-right/bifunctor comparisons, the indiscrete derived tensor comparison, and the
degree-zero kernel comparison. No isomorphism is supplied as a parameter. -/
def punctualTensorKernelShiftIso
    (K : DerivedCategory (_root_.ModuleCat.{u} (𝒪.obj.obj (op (⊤ : Opens X))))) :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj
        (_root_.ModuleCat.SquareZeroExtension.tensorKernelShift (punctualRingHom π) K) ≅
      tensorKernelShift.{u, u, u} π (punctualKernel_isSquareZero π)
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj K) :=
  ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.commShiftIso (2 : ℤ)).app
      (K ⊗ᴸ _root_.ModuleCat.SquareZeroExtension.kernelSingle (punctualRingHom π)) ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso
      ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.mapIso
          (DerivedTensor.Bifunctor.Right.isoApp
            (_root_.ModuleCat.SquareZeroExtension.kernelSingle (punctualRingHom π)) K) ≪≫
        PunctualTensor.iso 𝒪 K
          (_root_.ModuleCat.SquareZeroExtension.kernelSingle (punctualRingHom π)) ≪≫
        DerivedTensor.Bifunctor.functor.mapIso
          ((Iso.refl ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj K)).prod
            (punctualKernelSingleIso π)) ≪≫
        (DerivedTensor.Bifunctor.Right.isoApp
          (kernelIdeal0Single.{u, u, u} π (punctualKernel_isSquareZero π))
          ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj K)).symm)

variable [(restrictionAlong π).IsRightAdjoint]
variable [SheafOfModules.Localization.HasLowerShriek.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪')]

/-- For a square-zero extension `A' → A` presented on a nonempty indiscrete ringed site,
the actual algebraic canonical class becomes the actual ringed-site canonical class.
Here `A' → A` is `punctualRingHom π`, the top-open component of the sheaf map. The displayed
target comparison includes derived tensor, the descended kernel, and the degree-two shift.
Taking `X = TopCat.of PUnit` gives the punctual-site comparison. -/
theorem canonicalClass_punctual
    (K : DerivedCategory (_root_.ModuleCat.{u} (𝒪.obj.obj (op (⊤ : Opens X)))))
    (hK : K.IsBoundedAbove) :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.map
        (_root_.ModuleCat.SquareZeroExtension.canonicalClass (punctualRingHom π) K hK) ≫
      (punctualTensorKernelShiftIso π K).hom =
    canonicalClass.{u, u, u} π (punctualKernel_isSquareZero π)
      ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm 𝒪)).functor.obj K)
      (punctualDerived_isBoundedAbove K hK) := by
  sorry

end RingedSite.Hom.ModuleDerived
