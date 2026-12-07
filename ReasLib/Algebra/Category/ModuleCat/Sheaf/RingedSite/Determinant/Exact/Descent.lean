module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant.Exact.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Glue
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent of local determinant morphisms

The determinant formula associated to a locally split short complex first glues as a morphism
into the exterior algebra of the middle term.  It then factors through the determinant kernel.
This file keeps every piece of non-Prop descent data explicit: a covering family, an actual
splitting on each member, compatibility of the local formulas, and the kernel equation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v t t'

namespace SheafOfModules.RingedSite.Determinant.Exact

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})
variable {S : ShortComplex (ringedSiteModuleCategory J O)}

namespace DescentProof

variable (U : C)
variable [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

open SheafOfModules.RingedSite

-- Restriction preserves the sectionwise degree-one multiplication on pure tensors.
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
private theorem presheaf_leftTensor_over
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J O) :
    letI : MonoidalCategory (PresheafOfModules ((Over.forget U).op ⋙ (ringSheaf J O).obj)) :=
      Localization.Construction.precompMonoidalCategory O U
    letI : (PresheafOfModules.overFunctor (ringSheaf J O).obj U).Monoidal :=
      Localization.Construction.presheafMonoidal O U
    Functor.LaxMonoidal.μ (PresheafOfModules.overFunctor (ringSheaf J O).obj U)
        F.val (ExteriorAlgebra.presheaf O F) ≫
      (PresheafOfModules.ExteriorAlgebra.leftTensorHom O.obj F.val).over U ≫
        (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom =
      tensorHom (𝟙 (F.val.over U))
        (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom ≫
          PresheafOfModules.ExteriorAlgebra.leftTensorHom (O.over U).obj (F.val.over U) := by
  letI : MonoidalCategory (PresheafOfModules ((Over.forget U).op ⋙ (ringSheaf J O).obj)) :=
    Localization.Construction.precompMonoidalCategory O U
  letI : (PresheafOfModules.overFunctor (ringSheaf J O).obj U).Monoidal :=
    Localization.Construction.presheafMonoidal O U
  apply PresheafOfModules.hom_ext
  intro X
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x a
  let Z := (Over.forget U).op.obj X
  change _root_.ExteriorAlgebra.map
      (LinearMap.id : F.val.obj Z →ₗ[O.obj.obj Z] F.val.obj Z)
      (_root_.ExteriorAlgebra.ι (O.obj.obj Z) (show F.val.obj Z from x) *
        (show _root_.ExteriorAlgebra (O.obj.obj Z) (F.val.obj Z) from a)) =
    _root_.ExteriorAlgebra.ι (O.obj.obj Z) (show F.val.obj Z from x) *
      _root_.ExteriorAlgebra.map (LinearMap.id : F.val.obj Z →ₗ[O.obj.obj Z] F.val.obj Z)
        (show _root_.ExteriorAlgebra (O.obj.obj Z) (F.val.obj Z) from a)
  rw [_root_.ExteriorAlgebra.map_id]
  rfl

-- The monoidal localization lifting supplies the tensor compatibility of sheafification.
set_option backward.isDefEq.respectTransparency false in
omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
private theorem tensorIso_over (P Q : PresheafOfModules.{max u v} (ringSheaf J O).obj) :
    letI : MonoidalCategory (PresheafOfModules ((Over.forget U).op ⋙ (ringSheaf J O).obj)) :=
      Localization.Construction.precompMonoidalCategory O U
    letI : (PresheafOfModules.overFunctor (ringSheaf J O).obj U).Monoidal :=
      Localization.Construction.presheafMonoidal O U
    letI : (Localization.restriction O U).Monoidal :=
      Localization.restrictionMonoidal O U
    Functor.LaxMonoidal.μ (Localization.restriction O U)
        ((moduleSheafification O).obj P) ((moduleSheafification O).obj Q) ≫
      (Localization.restriction O U).map (ModuleSheafification.tensorIso O P Q).hom ≫
        (ModuleSheafification.overIso O U (tensorObj P Q)).hom =
      tensorHom (ModuleSheafification.overIso O U P).hom
          (ModuleSheafification.overIso O U Q).hom ≫
        (ModuleSheafification.tensorIso (O.over U) (P.over U) (Q.over U)).hom ≫
          (moduleSheafification (O.over U)).map
            (Functor.LaxMonoidal.μ
              (PresheafOfModules.overFunctor (ringSheaf J O).obj U) P Q) := by
  letI : MonoidalCategory (PresheafOfModules ((Over.forget U).op ⋙ (ringSheaf J O).obj)) :=
    Localization.Construction.precompMonoidalCategory O U
  letI : (PresheafOfModules.overFunctor (ringSheaf J O).obj U).Monoidal :=
    Localization.Construction.presheafMonoidal O U
  letI : (SheafOfModules.overFunctor (ringSheaf J O) U).Monoidal :=
    Localization.restrictionMonoidal O U
  letI : (moduleSheafification O).Monoidal := Tensor.sheafificationMonoidal O
  letI : (moduleSheafification (O.over U)).Monoidal :=
    Tensor.sheafificationMonoidal (O.over U)
  letI : (Localization.restriction O U).Monoidal := Localization.restrictionMonoidal O U
  letI : (PresheafOfModules.overFunctor (ringSheaf J O).obj U ⋙
      moduleSheafification (O.over U)).Monoidal := Localization.Construction.compositeMonoidal O U
  letI : _root_.CategoryTheory.Localization.Lifting
      (moduleSheafification O) (Tensor.weakEquivalences O)
      (PresheafOfModules.overFunctor (ringSheaf J O).obj U ⋙ moduleSheafification (O.over U))
      (SheafOfModules.overFunctor (ringSheaf J O) U) :=
    Localization.Construction.lifting O U
  haveI : (ModuleSheafification.overNatIso O U).hom.IsMonoidal := by
    exact _root_.CategoryTheory.Localization.Monoidal.lifting_isMonoidal
      (moduleSheafification O) (Tensor.weakEquivalences O)
      (SheafOfModules.overFunctor (ringSheaf J O) U)
      (PresheafOfModules.overFunctor (ringSheaf J O).obj U ⋙ moduleSheafification (O.over U))
  exact NatTrans.IsMonoidal.tensor (τ := (ModuleSheafification.overNatIso O U).hom) (X := P) (Y := Q)

-- The inverse sheafification comparison of a sheaf is the sheafification unit.
set_option backward.isDefEq.respectTransparency false in
omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
private theorem valIso_inv_val (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J O) :
    (moduleSheafificationValIso O F).inv.val =
      moduleSheafificationUnitToVal O F.val := by
  let e := moduleSheafificationValIso O F
  have h : (moduleSheafificationHomEquiv O F.val F) e.hom = 𝟙 F.val := by
    change (moduleSheafificationHomEquiv O F.val F)
      ((moduleSheafificationHomEquiv O F.val F).symm (𝟙 F.val)) = _
    exact (moduleSheafificationHomEquiv O F.val F).apply_symm_apply _
  haveI : IsIso e.hom.val :=
    ((SheafOfModules.forget _).mapIso e).isIso_hom
  apply (cancel_mono e.hom.val).1
  change (e.inv ≫ e.hom).val = _
  rw [e.inv_hom_id]
  exact h.symm

-- The inverse sheafification comparison commutes with restriction.
set_option backward.isDefEq.respectTransparency false in
omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
private theorem valIso_inv_over (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J O) :
    SheafOfModules.Hom.over (moduleSheafificationValIso O F).inv U ≫
        (ModuleSheafification.overIso O U F.val).hom =
      (moduleSheafificationValIso (O.over U) (F.over U)).inv := by
  apply (SheafOfModules.forget (ringSheaf (J.over U) (O.over U))).map_injective
  change PresheafOfModules.Hom.over (moduleSheafificationValIso O F).inv.val U ≫
    (ModuleSheafification.overIso O U F.val).hom.val =
      (moduleSheafificationValIso (O.over U) (F.over U)).inv.val
  rw [valIso_inv_val, valIso_inv_val]
  exact ModuleSheafification.unitToVal_overIso_hom O U F.val

-- Degree-one multiplication commutes with the canonical monoidal restriction.
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
private theorem leftTensorMap_over
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J O) :
    letI : (Localization.restriction O U).Monoidal := Localization.restrictionMonoidal O U
    Functor.LaxMonoidal.μ (Localization.restriction O U) F (ExteriorAlgebra.sheaf O F) ≫
      (Localization.restriction O U).map (ExteriorAlgebra.leftTensorMap O F) ≫
        (ExteriorAlgebra.overIso O U F).hom =
    tensorHom (𝟙 (F.over U)) (ExteriorAlgebra.overIso O U F).hom ≫
      ExteriorAlgebra.leftTensorMap (O.over U) (F.over U) := by
  letI : MonoidalCategory (PresheafOfModules ((Over.forget U).op ⋙ (ringSheaf J O).obj)) :=
    Localization.Construction.precompMonoidalCategory O U
  letI : (PresheafOfModules.overFunctor (ringSheaf J O).obj U).Monoidal :=
    Localization.Construction.presheafMonoidal O U
  letI : (Localization.restriction O U).Monoidal := Localization.restrictionMonoidal O U
  letI : (moduleSheafification O).Monoidal := Tensor.sheafificationMonoidal O
  letI : (moduleSheafification (O.over U)).Monoidal :=
    Tensor.sheafificationMonoidal (O.over U)
  have hS := _root_.SheafOfModules.Localization.ModuleSheafification.overIso_naturality
    (ringSheaf J O) U (PresheafOfModules.ExteriorAlgebra.leftTensorHom O.obj F.val)
  have hT := tensorIso_over O U F.val (ExteriorAlgebra.presheaf O F)
  have hP := presheaf_leftTensor_over O U F
  have hE := valIso_inv_over O U F
  have hn := Functor.LaxMonoidal.μ_natural (Localization.restriction O U)
    (moduleSheafificationValIso O F).inv (𝟙 (ExteriorAlgebra.sheaf O F))
  erw [_root_.CategoryTheory.Functor.map_id] at hn
  have hH := Functor.LaxMonoidal.μ_natural (moduleSheafification (O.over U))
    (𝟙 (F.val.over U)) (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom
  erw [_root_.CategoryTheory.Functor.map_id] at hH
  simp only [ExteriorAlgebra.leftTensorMap, ExteriorAlgebra.overIso, Iso.trans_hom,
    Functor.mapIso_hom, _root_.CategoryTheory.Functor.map_comp, Category.assoc]
  erw [reassoc_of% hS, ← reassoc_of% hn, reassoc_of% hT]
  erw [← _root_.CategoryTheory.Functor.map_comp_assoc,
    ← _root_.CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  erw [hP, _root_.CategoryTheory.Functor.map_comp (moduleSheafification (O.over U))
    (tensorHom (𝟙 (F.val.over U)) (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom)
    (PresheafOfModules.ExteriorAlgebra.leftTensorHom (O.over U).obj (F.val.over U)),
    ← reassoc_of% hH]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  erw [hE]
  rfl

open CategoryTheory.MonoidalClosed

-- Uncurrying detects the determinant kernel equation.
set_option backward.isDefEq.respectTransparency false in
private theorem comp_action_eq_zero_iff (F : ringedSiteModuleCategory J O)
    {K : ringedSiteModuleCategory J O} (a : K ⟶ ExteriorAlgebra.sheaf O F) :
    a ≫ Determinant.action F = 0 ↔
      tensorHom (𝟙 F) a ≫ ExteriorAlgebra.leftTensorMap O F = 0 := by
  have hu : uncurry (a ≫ Determinant.action F) =
      tensorHom (𝟙 F) a ≫ ExteriorAlgebra.leftTensorMap O F := by
    unfold Determinant.action
    rw [← InternalHom.curry_eq, uncurry_natural_left, uncurry_curry]
    simp only [tensorHom_def, id_whiskerRight, Category.id_comp]
  have hz : uncurry (0 : K ⟶ InternalHom.obj O F (ExteriorAlgebra.sheaf O F)) = 0 := by
    rw [uncurry_eq]
    change (tensorLeft F).map 0 ≫ _ = 0
    rw [Functor.map_zero, zero_comp]
  constructor
  · intro ha
    rw [← hu, ha, hz]
  · intro ha
    apply uncurry_injective
    rw [hu, ha, hz]

-- An annihilated ambient map remains annihilated after restriction.
set_option backward.isDefEq.respectTransparency false in
private theorem restricted_annihilator (F : ringedSiteModuleCategory J O)
    {K : ringedSiteModuleCategory J O} (a : K ⟶ ExteriorAlgebra.sheaf O F)
    (ha : a ≫ Determinant.action F = 0)
    (hcomp :
      letI : (Localization.restriction O U).Monoidal := Localization.restrictionMonoidal O U
      Functor.LaxMonoidal.μ (Localization.restriction O U) F (ExteriorAlgebra.sheaf O F) ≫
        (Localization.restriction O U).map (ExteriorAlgebra.leftTensorMap O F) ≫
          (ExteriorAlgebra.overIso O U F).hom =
      tensorHom (𝟙 (F.over U)) (ExteriorAlgebra.overIso O U F).hom ≫
        ExteriorAlgebra.leftTensorMap (O.over U) (F.over U)) :
    (SheafOfModules.Hom.over a U ≫ (ExteriorAlgebra.overIso O U F).hom) ≫
      Determinant.action (J := J.over U) (𝒪 := O.over U) (F.over U) = 0 := by
  letI : (Localization.restriction O U).Monoidal := Localization.restrictionMonoidal O U
  have hzero := (comp_action_eq_zero_iff O F a).1 ha
  apply (comp_action_eq_zero_iff (O.over U) (F.over U) _).2
  calc
    tensorHom (𝟙 (F.over U))
          (SheafOfModules.Hom.over a U ≫ (ExteriorAlgebra.overIso O U F).hom) ≫
        ExteriorAlgebra.leftTensorMap (O.over U) (F.over U) =
      tensorHom (𝟙 (F.over U)) (SheafOfModules.Hom.over a U) ≫
        tensorHom (𝟙 (F.over U)) (ExteriorAlgebra.overIso O U F).hom ≫
          ExteriorAlgebra.leftTensorMap (O.over U) (F.over U) := by
      simp only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
    _ = tensorHom (𝟙 (F.over U)) (SheafOfModules.Hom.over a U) ≫
        Functor.LaxMonoidal.μ (Localization.restriction O U) F (ExteriorAlgebra.sheaf O F) ≫
          (Localization.restriction O U).map (ExteriorAlgebra.leftTensorMap O F) ≫
            (ExteriorAlgebra.overIso O U F).hom := by rw [hcomp]
    _ = Functor.LaxMonoidal.μ (Localization.restriction O U) F K ≫
        (Localization.restriction O U).map (tensorHom (𝟙 F) a) ≫
          (Localization.restriction O U).map (ExteriorAlgebra.leftTensorMap O F) ≫
            (ExteriorAlgebra.overIso O U F).hom := by
      have h := Functor.LaxMonoidal.μ_natural (Localization.restriction O U) (𝟙 F) a
      erw [_root_.CategoryTheory.Functor.map_id] at h
      change tensorHom (𝟙 (F.over U)) (SheafOfModules.Hom.over a U) ≫
          Functor.LaxMonoidal.μ (Localization.restriction O U) F (ExteriorAlgebra.sheaf O F) =
        Functor.LaxMonoidal.μ (Localization.restriction O U) F K ≫
          (Localization.restriction O U).map (tensorHom (𝟙 F) a) at h
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫
          (Localization.restriction O U).map (ExteriorAlgebra.leftTensorMap O F) ≫
            (ExteriorAlgebra.overIso O U F).hom) h
    _ = 0 := by
      erw [← Functor.map_comp_assoc, hzero, Functor.map_zero]
      simp only [zero_comp, comp_zero]


open SheafOfModules.RingedSite.Determinant
open SheafOfModules.RingedSite.Determinant.Exact

-- The local ambient formula factors through the determinant using explicit kernel lifts.
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem localFactor {S : ShortComplex (ringedSiteModuleCategory.{u, v, max u v, max u v} J O)}
    (s : (S.map (Localization.restriction O U)).Splitting) :
    ∃ f : (tensorObj (sheaf S.X₁) (sheaf S.X₃)).over U ⟶
        sheaf (J := J.over U) (𝒪 := O.over U) (S.X₂.over U),
      splitAmbientHom O U s ≫ (ExteriorAlgebra.overIso O U S.X₂).hom =
        f ≫ ι (J := J.over U) (𝒪 := O.over U) (S.X₂.over U) := by
  letI : (Localization.restriction O U).Monoidal := Localization.restrictionMonoidal O U
  let a₁ : (sheaf (𝒪 := O) S.X₁).over U ⟶ ExteriorAlgebra.sheaf (O.over U) (S.X₁.over U) :=
    SheafOfModules.Hom.over (ι (𝒪 := O) S.X₁) U ≫ (ExteriorAlgebra.overIso O U S.X₁).hom
  let a₃ : (sheaf (𝒪 := O) S.X₃).over U ⟶ ExteriorAlgebra.sheaf (O.over U) (S.X₃.over U) :=
    SheafOfModules.Hom.over (ι (𝒪 := O) S.X₃) U ≫ (ExteriorAlgebra.overIso O U S.X₃).hom
  have h₁ : a₁ ≫ action (J := J.over U) (𝒪 := O.over U) (S.X₁.over U) = 0 :=
    restricted_annihilator O U S.X₁ (ι S.X₁)
      (kernelSubobject_arrow_comp (action S.X₁)) (leftTensorMap_over O U S.X₁)
  have h₃ : a₃ ≫ action (J := J.over U) (𝒪 := O.over U) (S.X₃.over U) = 0 :=
    restricted_annihilator O U S.X₃ (ι S.X₃)
      (kernelSubobject_arrow_comp (action S.X₃)) (leftTensorMap_over O U S.X₃)
  let d₁ : (sheaf (𝒪 := O) S.X₁).over U ⟶ sheaf (𝒪 := O.over U) (S.X₁.over U) :=
    lift (J := J.over U) (𝒪 := O.over U) (S.X₁.over U) a₁ h₁
  let d₃ : (sheaf (𝒪 := O) S.X₃).over U ⟶ sheaf (𝒪 := O.over U) (S.X₃.over U) :=
    lift (J := J.over U) (𝒪 := O.over U) (S.X₃.over U) a₃ h₃
  have hd₁ : d₁ ≫ ι (J := J.over U) (𝒪 := O.over U) (S.X₁.over U) = a₁ :=
    factorThruKernelSubobject_comp_arrow _ a₁ h₁
  have hd₃ : d₃ ≫ ι (J := J.over U) (𝒪 := O.over U) (S.X₃.over U) = a₃ :=
    factorThruKernelSubobject_comp_arrow _ a₃ h₃
  refine ⟨Functor.OplaxMonoidal.δ (Localization.restriction O U) (sheaf S.X₁) (sheaf S.X₃) ≫
    tensorHom d₁ d₃ ≫ splitHom (O.over U) (S := S.map (Localization.restriction O U)) s, ?_⟩
  rw [Category.assoc, Category.assoc]
  erw [splitHom_ι (O.over U) (S := S.map (Localization.restriction O U)) s]
  dsimp only [splitAmbientHom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [← Category.assoc, tensorHom_comp_tensorHom]
  erw [hd₁, hd₃]
  rfl

end DescentProof

/-- The family of local ambient determinant formulas associated to chosen splittings on a
family of objects. -/
@[stacks 0B38 "family of local ambient determinant morphisms"]
abbrev ambientFamily
    {I : Type t} (X : I → C)
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting) :
    ∀ i,
      (tensorObj (sheaf S.X₁) (sheaf S.X₃)).over (X i) ⟶
        (ExteriorAlgebra.sheaf O S.X₂).over (X i) :=
  fun i ↦ splitAmbientHom O (X i) (s i)

/-- Local ambient determinant formulas obtained from arbitrary splittings form a compatible
family on every covering family. -/
@[stacks 0B38 "compatibility of the local ambient determinant family"]
theorem ambientFamily_isCompatible
    {I : Type t} (X : I → C)
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting) :
    (InternalHom.localFamily O X (ambientFamily O X s)).IsCompatible := by
  apply (InternalHom.localFamily_isCompatible_iff O X (ambientFamily O X s)).2
  intro Z i j a b
  exact SplitAmbientHom.restrict_eq O (X i) a b (s i) (s j)

/-- A global ambient morphism has the local determinant formula associated to a family of
splittings when its restrictions realize `ambientFamily`. -/
@[stacks 0B38 "global ambient determinant formula"]
def IsAmbientFormula
    {I : Type t} (X : I → C)
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂) : Prop :=
  InternalHom.IsGluing O X (ambientFamily O X s) g

/-- On a covering family, the local ambient determinant formula has a unique global
realization.  The statement is choice-free: it does not manufacture morphism data from the
provisional internal-Hom sheaf proof. -/
@[stacks 0B38 "existence and uniqueness of the ambient determinant morphism"]
theorem existsUnique_ambientHom
    {I : Type t} {X : I → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X)
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting) :
    ∃! g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂,
      IsAmbientFormula O X s g := by
  exact InternalHom.existsUnique_isGluing O hX (ambientFamily O X s)
    (ambientFamily_isCompatible O X s)

/-- Global ambient determinant morphisms satisfying the local formula on any two splitting
covers agree. -/
@[stacks 0B38 "independence of the ambient determinant formula"]
theorem ambientHom_unique
    {I : Type t} {K : Type t'} {X : I → C} {Y : K → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [∀ k, HasWeakSheafify (J.over (Y k)) AddCommGrpCat.{max u v}]
    [∀ k, (J.over (Y k)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X) (hY : J.CoversTop Y)
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    (r : ∀ k, (S.map (Localization.restriction O (Y k))).Splitting)
    {g h : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂}
    (hg : IsAmbientFormula O X s g) (hh : IsAmbientFormula O Y r h) :
    g = h := by
  let Z : I ⊕ K → C := Sum.elim X Y
  let weakX : ∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v} :=
    inferInstance
  let weakY : ∀ k, HasWeakSheafify (J.over (Y k)) AddCommGrpCat.{max u v} :=
    inferInstance
  let eqX : ∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
    inferInstance
  let eqY : ∀ k, (J.over (Y k)).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
    inferInstance
  letI (i : I ⊕ K) : HasWeakSheafify (J.over (Z i)) AddCommGrpCat.{max u v} :=
    Sum.rec weakX weakY i
  letI (i : I ⊕ K) : (J.over (Z i)).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
    Sum.rec eqX eqY i
  let q : ∀ i, (S.map (Localization.restriction O (Z i))).Splitting :=
    fun i ↦ Sum.rec s r i
  have hZ : J.CoversTop Z := by
    intro W
    apply J.superset_covering _ (hX W)
    rintro T a ⟨i, ⟨b⟩⟩
    exact ⟨Sum.inl i, ⟨b⟩⟩
  obtain ⟨f, hf, _⟩ := existsUnique_ambientHom O hZ q
  calc
    g = f := InternalHom.hom_ext_of_coversTop O hX
      (fun i ↦ (hg i).trans (hf (Sum.inl i)).symm)
    _ = h := InternalHom.hom_ext_of_coversTop O hY
      (fun k ↦ (hf (Sum.inr k)).trans (hh k).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Every global realization of the local ambient determinant formula is annihilated by the
determinant action of the middle term. -/
@[reassoc, stacks 0B38 "the ambient determinant formula lies in the determinant"]
theorem ambientHom_comp_action
    {I : Type t} {X : I → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X)
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    {g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂}
    (hg : IsAmbientFormula O X s g) :
    g ≫ action S.X₂ = 0 := by
  apply (DescentProof.comp_action_eq_zero_iff O S.X₂ g).2
  apply InternalHom.hom_ext_of_coversTop O hX
  intro i
  letI : (Localization.restriction O (X i)).Monoidal := Localization.restrictionMonoidal O (X i)
  obtain ⟨f, hf⟩ := DescentProof.localFactor O (X i) (s i)
  have hi : SheafOfModules.Hom.over g (X i) ≫ (ExteriorAlgebra.overIso O (X i) S.X₂).hom =
      f ≫ ι (J := J.over (X i)) (𝒪 := O.over (X i)) (S.X₂.over (X i)) := by
    rw [hg i, hf]
  have hz : (SheafOfModules.Hom.over g (X i) ≫ (ExteriorAlgebra.overIso O (X i) S.X₂).hom) ≫
      action (J := J.over (X i)) (𝒪 := O.over (X i)) (S.X₂.over (X i)) = 0 := by
    rw [hi, Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  have hz' := (DescentProof.comp_action_eq_zero_iff (O.over (X i)) (S.X₂.over (X i)) _).1 hz
  change (Localization.restriction O (X i)).map
      (tensorHom (𝟙 S.X₂) g ≫ ExteriorAlgebra.leftTensorMap O S.X₂) =
    (Localization.restriction O (X i)).map 0
  erw [_root_.CategoryTheory.Functor.map_zero]
  apply (cancel_epi (Functor.LaxMonoidal.μ (Localization.restriction O (X i)) S.X₂
    (tensorObj (sheaf S.X₁) (sheaf S.X₃)))).1
  apply (cancel_mono (ExteriorAlgebra.overIso O (X i) S.X₂).hom).1
  simp only [comp_zero, zero_comp]
  have hn := Functor.LaxMonoidal.μ_natural (Localization.restriction O (X i)) (𝟙 S.X₂) g
  erw [_root_.CategoryTheory.Functor.map_id] at hn
  erw [_root_.CategoryTheory.Functor.map_comp, ← reassoc_of% hn]
  simp only [Category.assoc]
  erw [DescentProof.leftTensorMap_over O (X i) S.X₂]
  erw [← Category.assoc, tensorHom_comp_tensorHom]
  simp only [Category.id_comp]
  change tensorHom (𝟙 (S.X₂.over (X i)))
      (SheafOfModules.Hom.over g (X i) ≫ (ExteriorAlgebra.overIso O (X i) S.X₂).hom) ≫
    ExteriorAlgebra.leftTensorMap (O.over (X i)) (S.X₂.over (X i)) = 0
  exact hz'

/-- Lift an explicitly supplied ambient determinant morphism through the determinant kernel. -/
@[stacks 0B38 "lifting an ambient determinant morphism"]
noncomputable def liftAmbient
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂)
    (hdet : g ≫ action S.X₂ = 0) :
    tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂ :=
  lift S.X₂ g hdet

/-- The determinant lift recovers its supplied ambient morphism after the determinant
inclusion. -/
@[reassoc, stacks 0B38 "inclusion formula for an ambient determinant lift"]
theorem liftAmbient_ι
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂)
    (hdet : g ≫ action S.X₂ = 0) :
    liftAmbient O g hdet ≫ ι S.X₂ = g := by
  exact factorThruKernelSubobject_comp_arrow (action S.X₂) g hdet

/-- A determinant morphism has the prescribed local exact-sequence formula when, after the
determinant inclusion, each restriction is the split ambient formula. -/
@[stacks 0B38 "local formula for an exact-sequence determinant morphism"]
def IsFormula
    {I : Type t} (X : I → C)
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂) : Prop :=
  ∀ i, SheafOfModules.Hom.over g (X i) ≫
      SheafOfModules.Hom.over (ι S.X₂) (X i) = splitAmbientHom O (X i) (s i)

/-- The determinant-valued local formula is equivalent to the ambient local formula after
composing with the determinant inclusion. -/
@[stacks 0B38 "determinant and ambient local formulas"]
theorem isFormula_iff_isAmbientFormula
    {I : Type t} {X : I → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂) :
    IsFormula O X s g ↔ IsAmbientFormula O X s (g ≫ ι S.X₂) := by
  rfl

/-- Lifting an ambient morphism satisfying the local formula produces a determinant morphism
satisfying the corresponding local formula. -/
@[stacks 0B38 "local formula for the ambient determinant lift"]
theorem liftAmbient_isFormula
    {I : Type t} {X : I → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    {g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂}
    (hg : IsAmbientFormula O X s g) (hdet : g ≫ action S.X₂ = 0) :
    IsFormula O X s (liftAmbient O g hdet) := by
  apply (isFormula_iff_isAmbientFormula O s _).2
  rw [liftAmbient_ι]
  exact hg

/-- Determinant morphisms satisfying the local formula on any two splitting covers agree. -/
@[stacks 0B38 "uniqueness of the exact-sequence determinant formula"]
theorem formula_unique
    {I : Type t} {K : Type t'} {X : I → C} {Y : K → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [∀ k, HasWeakSheafify (J.over (Y k)) AddCommGrpCat.{max u v}]
    [∀ k, (J.over (Y k)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X) (hY : J.CoversTop Y)
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    (r : ∀ k, (S.map (Localization.restriction O (Y k))).Splitting)
    {g h : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂}
    (hg : IsFormula O X s g) (hh : IsFormula O Y r h) :
    g = h := by
  apply (cancel_mono (ι S.X₂)).1
  exact ambientHom_unique O hX hY s r
    ((isFormula_iff_isAmbientFormula O s g).1 hg)
    ((isFormula_iff_isAmbientFormula O r h).1 hh)

namespace IsAmbientFormula

/-- Lift an explicitly supplied global realization of the ambient local formula to the
determinant.  The kernel equation is derived from the ambient formula, so callers need not supply
it separately. -/
@[stacks 0B38 "determinant morphism from an explicit global ambient formula"]
noncomputable def toDeterminant
    {I : Type t} {X : I → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X)
    {s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting}
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂)
    (hg : IsAmbientFormula O X s g) :
    tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂ :=
  liftAmbient O g (ambientHom_comp_action O hX s hg)

/-- The determinant morphism obtained from an ambient formula recovers the supplied ambient map
after the determinant inclusion. -/
@[reassoc, stacks 0B38 "inclusion formula for the determinant lift of an ambient formula"]
theorem toDeterminant_ι
    {I : Type t} {X : I → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X)
    {s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting}
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂)
    (hg : IsAmbientFormula O X s g) :
    toDeterminant O hX g hg ≫ ι S.X₂ = g := by
  exact liftAmbient_ι O g (ambientHom_comp_action O hX s hg)

/-- The determinant lift of an ambient formula satisfies the corresponding determinant-valued
local formula. -/
@[stacks 0B38 "local formula for the determinant lift of an ambient formula"]
theorem toDeterminant_isFormula
    {I : Type t} {X : I → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X)
    {s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting}
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂)
    (hg : IsAmbientFormula O X s g) :
    IsFormula O X s (toDeterminant O hX g hg) := by
  exact liftAmbient_isFormula O s hg (ambientHom_comp_action O hX s hg)

/-- The determinant lift of an ambient formula is the unique determinant morphism realizing the
same local formula. -/
@[stacks 0B38 "uniqueness of the determinant lift of an ambient formula"]
theorem toDeterminant_eq
    {I : Type t} {X : I → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X)
    {s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting}
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ ExteriorAlgebra.sheaf O S.X₂)
    (hg : IsAmbientFormula O X s g)
    {f : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂}
    (hf : IsFormula O X s f) :
    toDeterminant O hX g hg = f := by
  exact formula_unique O hX hX s s (toDeterminant_isFormula O hX g hg) hf

end IsAmbientFormula

/-- On a splitting cover, there is a unique determinant morphism satisfying the local split
formula.  This is the choice-free canonical comparison API. -/
@[stacks 0B38 "existence and uniqueness of the exact-sequence determinant morphism"]
theorem existsUnique_formula
    {I : Type t} {X : I → C}
    [∀ i, HasWeakSheafify (J.over (X i)) AddCommGrpCat.{max u v}]
    [∀ i, (J.over (X i)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X)
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting) :
    ∃! g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂,
      IsFormula O X s g := by
  obtain ⟨g, hg, _⟩ := existsUnique_ambientHom O hX s
  refine ⟨IsAmbientFormula.toDeterminant O hX g hg,
    IsAmbientFormula.toDeterminant_isFormula O hX g hg, ?_⟩
  intro f hf
  exact (IsAmbientFormula.toDeterminant_eq O hX g hg hf).symm

namespace IsFormula

/-- A determinant morphism satisfying the split formula restricts to an isomorphism on each
member of the splitting family when both endpoint module sheaves are finite locally free. -/
@[stacks 0B38 "local invertibility of the exact-sequence determinant formula"]
theorem isIso_restriction
    {I : Type t} {X : I → C}
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂)
    (hg : IsFormula O X s g) (i : I)
    [SheafOfModules.IsFiniteLocallyFree S.X₁]
    [SheafOfModules.IsFiniteLocallyFree S.X₃] :
    IsIso ((Localization.restriction O (X i)).map g) := sorry

end IsFormula

/-- A determinant morphism satisfying the local split formula is invertible when both endpoint
module sheaves are finite locally free. -/
@[stacks 0B38 "the exact-sequence determinant formula is an isomorphism"]
theorem formula_isIso
    {I : Type t} {X : I → C}
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X)
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    (g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂)
    (hg : IsFormula O X s g)
    [SheafOfModules.IsFiniteLocallyFree S.X₁]
    [SheafOfModules.IsFiniteLocallyFree S.X₃] : IsIso g := by
  exact Localization.isIso_of_coversTop O hX
    (fun i ↦ IsFormula.isIso_restriction O s g hg i)

/-- On a splitting cover, the local formula uniquely characterizes an invertible determinant
morphism when both endpoint module sheaves are finite locally free. -/
@[stacks 0B38 "unique invertible exact-sequence determinant comparison"]
theorem existsUnique_formula_isIso
    {I : Type t} {X : I → C}
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (hX : J.CoversTop X)
    (s : ∀ i, (S.map (Localization.restriction O (X i))).Splitting)
    [SheafOfModules.IsFiniteLocallyFree S.X₁]
    [SheafOfModules.IsFiniteLocallyFree S.X₃] :
    ∃! g : tensorObj (sheaf S.X₁) (sheaf S.X₃) ⟶ sheaf S.X₂,
      IsFormula O X s g ∧ IsIso g := by
  obtain ⟨g, hg, hu⟩ := existsUnique_formula O hX s
  exact ⟨g, ⟨hg, formula_isIso O hX s g hg⟩, fun f hf ↦ hu f hf.1⟩

-- `ambientFamily`, `IsAmbientFormula`, and `IsFormula` contain only displayed map data.
-- `liftAmbient` receives both its ambient morphism and kernel equation explicitly.
-- `IsAmbientFormula.toDeterminant` still receives the ambient morphism explicitly; the derived
-- kernel equation is only the Prop-valued witness passed to the canonical determinant lift.

end SheafOfModules.RingedSite.Determinant.Exact
