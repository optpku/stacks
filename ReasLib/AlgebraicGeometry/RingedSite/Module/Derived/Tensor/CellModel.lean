module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
public import Mathlib.Algebra.Homology.Monoidal
public import ReasLib.CategoryTheory.Functor.Derived.Deformation
public import ReasLib.CategoryTheory.Localization.FormalIso
public import Mathlib.CategoryTheory.Localization.Prod
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor

/-! # Derived tensor from functorial cell complexes -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace RingedSite.NativeDerived.CellTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (O : Sheaf J CommRingCat.{w})

/-- Cochain complexes of modules over the commutative coefficient sheaf. -/
abbrev Complex := CochainComplex (ModuleCat.{w} (ofCommRingSheaf J O)) ℤ

/-- Localization of module complexes into the native standard derived category. -/
abbrev Q : Complex O ⥤ category.{w} (ofCommRingSheaf J O) :=
  @DerivedCategory.Q _ _ (abelian.{w} (ofCommRingSheaf J O))
    (hasDerivedCategory.{w} (ofCommRingSheaf J O))

/-- Quasi-isomorphisms of module complexes. -/
abbrev quasiIso : MorphismProperty (Complex O) :=
  HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)

/-- The native standard derived localization inverts exactly the module quasi-isomorphisms. -/
instance qIsLocalization : (Q O).IsLocalization (quasiIso O) := inferInstance

/-- The actual functorial cell replacement of a module complex. -/
abbrev replacement : Complex O ⥤ Complex O := SheafOfModules.CellReplacement.functor

/-- The original augmentation of the cell replacement. -/
abbrev augmentation : replacement O ⟶ 𝟭 (Complex O) :=
  SheafOfModules.CellReplacement.augmentationNatTrans

/-- Ordinary tensor totalization of two module complexes. -/
def tensorComplex : Complex O × Complex O ⥤ Complex O :=
  Functor.uncurry.obj ((curriedTensor (ModuleCat.{w} (ofCommRingSheaf J O))).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
    HomologicalComplex₂.totalFunctor _ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

/-- Total tensor product of the two actual cell replacement complexes. -/
def cochain : Complex O × Complex O ⥤ Complex O :=
  ((replacement O).prod (replacement O)) ⋙ tensorComplex O

/-- Localized tensor of cell replacements inverts pairs of quasi-isomorphisms. -/
theorem invertsQuasiIso :
    ((quasiIso O).prod (quasiIso O)).IsInvertedBy (cochain O ⋙ Q O) := by
  letI cellNativeAbelian : Abelian (ModuleCat.{w} (ofCommRingSheaf J O)) :=
    RingedSite.NativeDerived.abelian.{w} (ofCommRingSheaf J O)
  letI cellNativeDerived : HasDerivedCategory (ModuleCat.{w} (ofCommRingSheaf J O)) :=
    HasDerivedCategory.standard (ModuleCat.{w} (ofCommRingSheaf J O))
  letI cellGradedHasTensor
      (X Y : GradedObject ℤ (ModuleCat.{w} (ofCommRingSheaf J O))) :
      GradedObject.HasTensor X Y := by
    intro n
    infer_instance
  letI cellGradedGoodTensor₁₂
      (X Y Z : GradedObject ℤ (ModuleCat.{w} (ofCommRingSheaf J O))) :
      GradedObject.HasGoodTensor₁₂Tensor X Y Z := by
    intro i j
    change PreservesColimit _ (tensorRight (Z j))
    infer_instance
  letI cellGradedGoodTensor₂₃
      (X Y Z : GradedObject ℤ (ModuleCat.{w} (ofCommRingSheaf J O))) :
      GradedObject.HasGoodTensorTensor₂₃ X Y Z := by
    intro i j
    change PreservesColimit _ (tensorLeft (X i))
    infer_instance
  letI cellGradedTensor₄Ext
      (X Y Z W : GradedObject ℤ (ModuleCat.{w} (ofCommRingSheaf J O))) :
      GradedObject.HasTensor₄ObjExt X Y Z W := by
    intro i j
    change PreservesColimit _ (tensorLeft (X i))
    infer_instance
  intro A B f hf
  let replacementMap_quasiIso {K L : Complex O} (g : K ⟶ L)
      (hg : QuasiIso g) : QuasiIso ((replacement O).map g) := by
    letI h_g : QuasiIso g := hg
    letI : QuasiIso ((augmentation O).app K) :=
      SheafOfModules.CellReplacement.augmentation_quasiIso K
    letI : QuasiIso ((augmentation O).app L) :=
      SheafOfModules.CellReplacement.augmentation_quasiIso L
    apply (quasiIso_iff_comp_right ((replacement O).map g)
      ((augmentation O).app L)).mp
    rw [(augmentation O).naturality g]
    change QuasiIso ((augmentation O).app K ≫ g)
    exact quasiIso_comp ((augmentation O).app K) g
      (hφ := inferInstance) (hφ' := hg)
  let a := ((replacement O).map f.1)
  let b := ((replacement O).map f.2)
  have ha : QuasiIso a := replacementMap_quasiIso f.1 hf.1
  have hb : QuasiIso b := replacementMap_quasiIso f.2 hf.2
  letI := ha
  letI := hb
  letI : QuasiIso (HomologicalComplex.tensorHom a
      (𝟙 ((replacement O).obj A.2))) :=
    CochainComplex.IsKFlat.quasiIso_tensorHom_left
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat A.2) a
  have hbTensor : QuasiIso (HomologicalComplex.tensorHom
      (𝟙 ((replacement O).obj B.1)) b) := by
    let e : Arrow.mk (HomologicalComplex.tensorHom
        (𝟙 ((replacement O).obj B.1)) b) ≅
        Arrow.mk (HomologicalComplex.tensorHom b
          (𝟙 ((replacement O).obj B.1))) :=
      Arrow.isoMk (β_ ((replacement O).obj B.1) ((replacement O).obj A.2))
        (β_ ((replacement O).obj B.1) ((replacement O).obj B.2)) (by
          change (β_ ((replacement O).obj B.1) ((replacement O).obj A.2)).hom ≫
              HomologicalComplex.tensorHom b (𝟙 ((replacement O).obj B.1)) =
            HomologicalComplex.tensorHom (𝟙 ((replacement O).obj B.1)) b ≫
              (β_ ((replacement O).obj B.1) ((replacement O).obj B.2)).hom
          exact (BraidedCategory.braiding_naturality
            (𝟙 ((replacement O).obj B.1)) b).symm)
    exact ((quasiIso O).arrow_mk_iso_iff e).mpr
      (CochainComplex.IsKFlat.quasiIso_tensorHom_left
        (SheafOfModules.RingedSite.CellReplacement.model_isKFlat B.1) b)
  have hcomp : QuasiIso (HomologicalComplex.tensorHom a b) := by
    letI := hbTensor
    haveI := quasiIso_comp
      (HomologicalComplex.tensorHom a (𝟙 ((replacement O).obj A.2)))
      (HomologicalComplex.tensorHom (𝟙 ((replacement O).obj B.1)) b)
      (hφ := inferInstance) (hφ' := inferInstance)
    change QuasiIso ((a ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ b)) at this
    change QuasiIso (a ⊗ₘ b)
    rw [MonoidalCategory.tensorHom_comp_tensorHom] at this
    simpa only [Category.comp_id, Category.id_comp] using this
  exact (Localization.isoOfHom (Q O) (quasiIso O)
    (HomologicalComplex.tensorHom a b) hcomp).isIso_hom

/-- Derived tensor obtained by localizing total tensor of actual cell replacements. -/
def functor : category.{w} (ofCommRingSheaf J O) ×
    category.{w} (ofCommRingSheaf J O) ⥤ category.{w} (ofCommRingSheaf J O) :=
  Localization.lift (cochain O ⋙ Q O) (invertsQuasiIso O) ((Q O).prod (Q O))

/-- On original complexes, derived tensor is the localized tensor of their cell replacements. -/
def computation : ((Q O).prod (Q O)) ⋙ functor O ≅ cochain O ⋙ Q O :=
  Localization.fac (cochain O ⋙ Q O) (invertsQuasiIso O) ((Q O).prod (Q O))

set_option backward.isDefEq.respectTransparency false

-- These are the native owners already used explicitly by `Q`.
local instance cellNativeAbelian : Abelian (ModuleCat.{w} (ofCommRingSheaf J O)) :=
  RingedSite.NativeDerived.abelian.{w} (ofCommRingSheaf J O)

local instance cellNativeDerived : HasDerivedCategory (ModuleCat.{w} (ofCommRingSheaf J O)) :=
  HasDerivedCategory.standard (ModuleCat.{w} (ofCommRingSheaf J O))

-- Only countable coproducts occur; shaped tensor preservation avoids a size bound on the site.
local instance cellGradedHasTensor
    (X Y : GradedObject ℤ (ModuleCat.{w} (ofCommRingSheaf J O))) :
    GradedObject.HasTensor X Y := by
  intro n
  infer_instance

local instance cellGradedGoodTensor₁₂
    (X Y Z : GradedObject ℤ (ModuleCat.{w} (ofCommRingSheaf J O))) :
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by
  intro i j
  change PreservesColimit _ (tensorRight (Z j))
  infer_instance

local instance cellGradedGoodTensor₂₃
    (X Y Z : GradedObject ℤ (ModuleCat.{w} (ofCommRingSheaf J O))) :
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by
  intro i j
  change PreservesColimit _ (tensorLeft (X i))
  infer_instance

local instance cellGradedTensor₄Ext
    (X Y Z W : GradedObject ℤ (ModuleCat.{w} (ofCommRingSheaf J O))) :
    GradedObject.HasTensor₄ObjExt X Y Z W := by
  intro i j
  change PreservesColimit _ (tensorLeft (X i))
  infer_instance

/-- Augmenting the left tensor factor is a quasi-isomorphism when the other factor is K-flat. -/
theorem augmentationLeft_quasiIso (K L : Complex O) (hL : L.IsKFlat) :
    QuasiIso (HomologicalComplex.tensorHom ((augmentation O).app K) (𝟙 L)) := by
  letI : QuasiIso ((augmentation O).app K) :=
    SheafOfModules.CellReplacement.augmentation_quasiIso K
  exact CochainComplex.IsKFlat.quasiIso_tensorHom_left hL ((augmentation O).app K)

/-- Augmenting the right tensor factor is a quasi-isomorphism when the other factor is K-flat. -/
theorem augmentationRight_quasiIso (K L : Complex O) (hK : K.IsKFlat) :
    QuasiIso (HomologicalComplex.tensorHom (𝟙 K) ((augmentation O).app L)) := by
  let e : Arrow.mk (HomologicalComplex.tensorHom (𝟙 K) ((augmentation O).app L)) ≅
      Arrow.mk (HomologicalComplex.tensorHom ((augmentation O).app L) (𝟙 K)) :=
    Arrow.isoMk (β_ K ((replacement O).obj L)) (β_ K L) (by
      exact (BraidedCategory.braiding_naturality (𝟙 K) ((augmentation O).app L)).symm)
  exact ((quasiIso O).arrow_mk_iso_iff e).mpr (augmentationLeft_quasiIso O L K hK)

/-- The derived tensor counit is induced by the two original cell augmentations. -/
def counit : ((Q O).prod (Q O)) ⋙ functor O ⟶ tensorComplex O ⋙ Q O :=
  Functor.LeftDerived.Deformation.counit ((Q O).prod (Q O))
    ((replacement O).prod (replacement O)) ((augmentation O).prod (augmentation O))
    (tensorComplex O ⋙ Q O) (functor O) (computation O)

/-- The specified counit is the computation comparison followed by the two augmentations. -/
@[reassoc]
theorem counit_app (K L : Complex O) :
    (counit O).app (K, L) = (computation O).hom.app (K, L) ≫
      (Q O).map (HomologicalComplex.tensorHom
        ((augmentation O).app K) ((augmentation O).app L)) := by
  change (computation O).hom.app (K, L) ≫
      (Q O).map (HomologicalComplex.tensorHom
        ((augmentation O).app K) ((augmentation O).app L)) ≫ 𝟙 _ = _
  simp

/-- Factor the double augmentation through `K ⊗ P(L)`. -/
theorem tensorAugmentation_fac (K L : Complex O) :
    HomologicalComplex.tensorHom ((augmentation O).app K) ((augmentation O).app L) =
      HomologicalComplex.tensorHom ((augmentation O).app K) (𝟙 ((replacement O).obj L)) ≫
        HomologicalComplex.tensorHom (𝟙 K) ((augmentation O).app L) := by
  change ((augmentation O).app K ⊗ₘ (augmentation O).app L) =
    (((augmentation O).app K ⊗ₘ 𝟙 _) ≫ (𝟙 K ⊗ₘ (augmentation O).app L))
  simp only [MonoidalCategory.tensorHom_id]
  exact MonoidalCategory.tensorHom_def _ _

/-- The first unit-input step uses K-flatness of the actual replacement of `L`. -/
theorem unitAugmentationLeft_isIso (L : Complex O) :
    IsIso ((Q O).map (HomologicalComplex.tensorHom
      ((augmentation O).app (𝟙_ (Complex O))) (𝟙 ((replacement O).obj L)))) := by
  exact Localization.inverts (Q O) (quasiIso O) _
    (augmentationLeft_quasiIso O _ _
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat L))

/-- Ordinary left unitors identify the second unit-input step with the original augmentation. -/
theorem unitAugmentationRight_eq (L : Complex O) :
    HomologicalComplex.tensorHom (𝟙 (𝟙_ (Complex O))) ((augmentation O).app L) =
      (λ_ ((replacement O).obj L)).hom ≫ (augmentation O).app L ≫ (λ_ L).inv := by
  change (𝟙_ (Complex O)) ◁ (augmentation O).app L = _
  rw [← Category.assoc, ← MonoidalCategory.leftUnitor_naturality]
  simp

/-- The second step is invertible after localization without a K-flatness assumption on `L`. -/
theorem unitAugmentationRight_isIso (L : Complex O) :
    IsIso ((Q O).map (HomologicalComplex.tensorHom
      (𝟙 (𝟙_ (Complex O))) ((augmentation O).app L))) := by
  rw [unitAugmentationRight_eq, Functor.map_comp, Functor.map_comp]
  letI : IsIso ((Q O).map ((augmentation O).app L)) :=
    Localization.inverts (Q O) (quasiIso O) _
      (SheafOfModules.CellReplacement.augmentation_quasiIso L)
  infer_instance

/-- The actual unit-input counit factors through the two localized augmentation steps. -/
@[reassoc]
theorem unitCounit_fac (L : Complex O) :
    (counit O).app (𝟙_ (Complex O), L) =
      (computation O).hom.app (𝟙_ (Complex O), L) ≫
        (Q O).map (HomologicalComplex.tensorHom
          ((augmentation O).app (𝟙_ (Complex O))) (𝟙 ((replacement O).obj L))) ≫
        (Q O).map (HomologicalComplex.tensorHom
          (𝟙 (𝟙_ (Complex O))) ((augmentation O).app L)) := by
  rw [counit_app, tensorAugmentation_fac, Functor.map_comp]

/-- The specified augmentation counit on a unit input is invertible for every complex. -/
theorem unitCounit_isIso (L : Complex O) :
    IsIso ((counit O).app (𝟙_ (Complex O), L)) := by
  rw [unitCounit_fac]
  letI := unitAugmentationLeft_isIso O L
  letI := unitAugmentationRight_isIso O L
  infer_instance

/-- The unit computation uses the inverse of the now-proved invertible, fixed counit. -/
def unitIso (L : Complex O) :
    (functor O).obj ((Q O).obj (𝟙_ (Complex O)), (Q O).obj L) ≅ (Q O).obj L := by
  letI := unitCounit_isIso O L
  exact asIso ((counit O).app (𝟙_ (Complex O), L)) ≪≫ (Q O).mapIso (λ_ L)

/-- The forward unit computation is exactly the actual counit followed by the ordinary unitor. -/
@[simp]
theorem unitIso_hom (L : Complex O) :
    (unitIso O L).hom = (counit O).app (𝟙_ (Complex O), L) ≫
      (Q O).map (λ_ L).hom := rfl

/-- The augmented cell tensor model, with its specified augmentation-based universal extension maps. -/
def derivedModel : Functor.LeftDerived.Model (tensorComplex O ⋙ Q O)
    ((Q O).prod (Q O)) ((quasiIso O).prod (quasiIso O)) :=
  let F := tensorComplex O ⋙ Q O
  let hAug := fun P : Complex O × Complex O ↦
    let K := (replacement O).obj P.1
    let L := (replacement O).obj P.2
    let a := (augmentation O).app K
    let b := (augmentation O).app L
    let f : (((replacement O).obj K), ((replacement O).obj L)) ⟶
        (K, ((replacement O).obj L)) := (a, 𝟙 _)
    let g : (K, ((replacement O).obj L)) ⟶ (K, L) := (𝟙 _, b)
    let heq : F.map (a, b) = F.map f ≫ F.map g :=
      (congrArg F.map (CategoryTheory.Prod.hom_ext (Category.comp_id a)
        (Category.id_comp b))).symm.trans (F.map_comp f g)
    Eq.mpr (congrArg IsIso heq)
      (IsIso.comp_isIso'
        (Localization.inverts (Q O) (quasiIso O) _
          (augmentationLeft_quasiIso O K ((replacement O).obj L)
            (SheafOfModules.RingedSite.CellReplacement.model_isKFlat L)))
        (Localization.inverts (Q O) (quasiIso O) _
          (augmentationRight_quasiIso O K L
            (SheafOfModules.RingedSite.CellReplacement.model_isKFlat P.1))))
  ⟨functor O, counit O,
    Functor.LeftDerived.Deformation.isLeftDerived ((Q O).prod (Q O))
      ((quasiIso O).prod (quasiIso O)) ((replacement O).prod (replacement O))
      ((augmentation O).prod (augmentation O))
      (fun P ↦ ⟨SheafOfModules.CellReplacement.augmentation_quasiIso P.1,
        SheafOfModules.CellReplacement.augmentation_quasiIso P.2⟩)
      F (functor O) (computation O) hAug⟩

/-- The double augmentation is inverted on pairs of replacement objects. -/
theorem replacementAugmentation_isIso (K L : Complex O) :
    IsIso ((Q O).map (HomologicalComplex.tensorHom
      ((augmentation O).app ((replacement O).obj K))
      ((augmentation O).app ((replacement O).obj L)))) := by
  rw [tensorAugmentation_fac, Functor.map_comp]
  letI := Localization.inverts (Q O) (quasiIso O) _
    (augmentationLeft_quasiIso O ((replacement O).obj K)
      ((replacement O).obj ((replacement O).obj L))
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat
        ((replacement O).obj L)))
  letI := Localization.inverts (Q O) (quasiIso O) _
    (augmentationRight_quasiIso O ((replacement O).obj K) ((replacement O).obj L)
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat K))
  infer_instance

/-- With K-flat resolutions available, the cell counit computes tensoring with any
K-flat right input, even when the left input is not K-flat. -/
theorem kFlatRightCounit_isIso
    [HomotopyCategory.KFlat.HasResolutions (ModuleCat.{w} (ofCommRingSheaf J O))]
    (K L : Complex O) (hL : L.IsKFlat) :
    IsIso ((counit O).app (K, L)) := by
  rw [counit_app, tensorAugmentation_fac, Functor.map_comp]
  letI := Localization.inverts (Q O) (quasiIso O) _
    (augmentationLeft_quasiIso O K ((replacement O).obj L)
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat L))
  letI : QuasiIso ((augmentation O).app L) :=
    SheafOfModules.CellReplacement.augmentation_quasiIso L
  letI := Localization.inverts (Q O) (quasiIso O) _
    (CochainComplex.IsKFlat.quasiIso_tensorHom_right K
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat L) hL
      ((augmentation O).app L))
  infer_instance

section CanonicalComparison

open CategoryTheory.DerivedCategory.DerivedTensor

/-- The homotopy-source model is the descent of the actual cell computation and augmentation. -/
def homotopyModel : Functor.LeftDerived.Model
    (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{w} (ofCommRingSheaf J O)))
    (DerivedCategory.DerivedTensor.Bifunctor.localization (C := ModuleCat.{w} (ofCommRingSheaf J O)))
    (DerivedCategory.DerivedTensor.Bifunctor.qis (C := ModuleCat.{w} (ofCommRingSheaf J O))) :=
  DerivedCategory.DerivedTensor.Bifunctor.replacementModel
    (C := ModuleCat.{w} (ofCommRingSheaf J O)) ((replacement O).prod (replacement O))
    ((augmentation O).prod (augmentation O))
    (fun A ↦ ⟨SheafOfModules.CellReplacement.augmentation_quasiIso A.1,
      SheafOfModules.CellReplacement.augmentation_quasiIso A.2⟩)
    (functor O) (computation O) (fun A ↦ replacementAugmentation_isIso O A.1 A.2)

set_option maxHeartbeats 1000000 in
/-- Descent through the homotopy quotient retains the original cell counit on complexes. -/
@[reassoc]
theorem homotopyModel_counit_app (K L : Complex O) :
    (functor O).map
        ((DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
          (C := ModuleCat.{w} (ofCommRingSheaf J O))).inv.app (K, L)) ≫
      (homotopyModel O).counit.app
        ((DerivedCategory.DerivedTensor.Bifunctor.complexQuotient
          (C := ModuleCat.{w} (ofCommRingSheaf J O))).obj (K, L)) ≫
      (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom =
        (counit O).app (K, L) := by
  exact (DerivedCategory.DerivedTensor.Bifunctor.replacementModel_counit_app
    (C := ModuleCat.{w} (ofCommRingSheaf J O))
    ((replacement O).prod (replacement O)) ((augmentation O).prod (augmentation O))
    (fun A ↦ ⟨SheafOfModules.CellReplacement.augmentation_quasiIso A.1,
      SheafOfModules.CellReplacement.augmentation_quasiIso A.2⟩)
    (functor O) (computation O) (fun A ↦ replacementAugmentation_isIso O A.1 A.2) K L).trans
      (counit_app O K L).symm

/-- The augmentation-based cell model supplies the canonical two-variable derived existence law. -/
theorem hasCanonicalBifunctor :
    DerivedCategory.DerivedTensor.Bifunctor.Has (C := ModuleCat.{w} (ofCommRingSheaf J O)) := by
  letI := (homotopyModel O).isLeftDerived
  exact Functor.HasLeftDerivedFunctor.mk'
    (LF := (homotopyModel O).functor) (α := (homotopyModel O).counit)
    (W := DerivedCategory.DerivedTensor.Bifunctor.qis
      (C := ModuleCat.{w} (ofCommRingSheaf J O)))

variable [DerivedCategory.DerivedTensor.Bifunctor.Has (C := ModuleCat.{w} (ofCommRingSheaf J O))]

/-- The specified universal comparison from canonical derived tensor to the actual cell model. -/
def canonicalIso :
    DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{w} (ofCommRingSheaf J O)) ≅ functor O := by
  letI := (homotopyModel O).isLeftDerived
  exact DerivedCategory.DerivedTensor.Bifunctor.modelIso (homotopyModel O).functor (homotopyModel O).counit

/-- The canonical comparison intertwines the fixed counit with the actual double augmentation. -/
@[reassoc]
theorem canonicalIso_hom_counit (K L : Complex O) :
    (canonicalIso O).hom.app ((Q O).obj K, (Q O).obj L) ≫
      (counit O).app (K, L) = DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L := by
  rw [← homotopyModel_counit_app O K L]
  exact DerivedCategory.DerivedTensor.Bifunctor.modelIso_counitAppOfQ (homotopyModel O) K L

/-- The canonical derived counit inherits the computation on a K-flat right input
from the specified augmentation-based cell model. -/
theorem canonicalKFlatRightCounit_isIso
    [HomotopyCategory.KFlat.HasResolutions (ModuleCat.{w} (ofCommRingSheaf J O))]
    (K L : Complex O) (hL : L.IsKFlat) :
    IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L) := by
  rw [← canonicalIso_hom_counit O]
  letI := kFlatRightCounit_isIso O K L hL
  infer_instance

/-- The canonical, specified unit-input counit is invertible for every complex `L`. -/
theorem canonicalUnitCounit_isIso (L : Complex O) :
    IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ (𝟙_ (Complex O)) L) := by
  rw [← canonicalIso_hom_counit O]
  letI := unitCounit_isIso O L
  infer_instance

end CanonicalComparison

end RingedSite.NativeDerived.CellTensor
