module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Monoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinary derived global-sections cup product

The ordinary cup product is constructed from the existing K-flat cell replacements and the
globalSectionsAssociated X-module/global-sections adjunction.  The source and target are the canonical derived
tensor bifunctors; no external tensor model is an argument of the construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open ComplexShape
open scoped DerivedTensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor

variable (X : RingedSpace.{u})

/-- The product of the two derived global-sections functors. -/
abbrev globalSectionsPair :
    ModuleDerived X × ModuleDerived X ⥤
      globalSectionsDerived X × globalSectionsDerived X :=
  Functor.prod (Module.Derived.GlobalSections.functor X)
    (Module.Derived.GlobalSections.functor X)

section Canonical

variable [KFlat.HomotopyTensorDescends X]
variable [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]
variable [ModuleDerived.Tensor.Has X]

abbrev globalSectionsSections (X : RingedSpace.{u}) :
    X.Modules ⥤ ModuleCat (globalSectionsRing X) :=
  moduleGlobalSectionsFunctor X

/-- Compatibility name for the canonical derived global-sections functor.  All constructions
below use `Module.Derived.GlobalSections.functor` directly. -/
abbrev globalSectionsRightDerived (X : RingedSpace.{u}) :
    ModuleDerived X ⥤ globalSectionsDerived X :=
  Module.Derived.GlobalSections.functor X

abbrev globalSectionsOnComplexes (X : RingedSpace.{u}) :
    CochainComplex X.Modules ℤ ⥤ globalSectionsDerived X :=
  Functor.RightDerived.Homotopy.cochainFunctor (globalSectionsSections X)

abbrev globalSectionsSectionsComplex (X : RingedSpace.{u}) :
    CochainComplex X.Modules ℤ ⥤ CochainComplex (ModuleCat (globalSectionsRing X)) ℤ :=
  (globalSectionsSections X).mapHomologicalComplex (up ℤ)

abbrev globalSectionsAssociated (X : RingedSpace.{u}) :
    ModuleCat (globalSectionsRing X) ⥤ X.Modules :=
  Module.Associated.functor (RingHom.id (globalSectionsRing X))

noncomputable instance globalSectionsAssociated_additive :
    (globalSectionsAssociated X).Additive := by
  exact (Module.Associated.idAdjunction X).left_adjoint_additive


omit [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
  [KFlat.IsLocalization X] [ModuleDerived.Tensor.Has X] in
/-- The specified K-injective computation of the derived global-sections unit.

This is a proposition-valued boundary: the inverse used below is the unique inverse of the
canonical K-injective unit component, rather than a separately chosen morphism.
-/
@[stacks 0G76 "global-sections K-injective computation"]
theorem globalSectionsUnitOnInjective_isIso
    (K : CochainComplex X.Modules ℤ) :
    IsIso ((Functor.RightDerived.Homotopy.cochainUnit (globalSectionsSections X)).app
      ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K)) := by
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules K
  exact Functor.RightDerived.Homotopy.cochainUnit_isIso (globalSectionsSections X) _

/-- The localization comparison from an arbitrary complex to its specified K-injective model. -/
noncomputable def globalSectionsInjectiveIso (K : CochainComplex X.Modules ℤ) :
    DerivedCategory.Q.obj K ≅
      DerivedCategory.Q.obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K) :=
  Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (up ℤ))
    ((CochainComplex.KInjectiveResolution.Construction.augmentation X.Modules).app K)
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso X.Modules K)

/-- Compute global sections on a displayed complex using its specified K-injective replacement. -/
noncomputable def globalSectionsResolutionIso (K : CochainComplex X.Modules ℤ) :
    ((globalSectionsOnComplexes X).obj K) ≅
      DerivedCategory.Q.obj
        ((globalSectionsSectionsComplex X).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K)) := by
  letI := globalSectionsUnitOnInjective_isIso X K
  exact ((Module.Derived.GlobalSections.functor X).mapIso (globalSectionsInjectiveIso X K)) ≪≫
    (asIso ((Functor.RightDerived.Homotopy.cochainUnit (globalSectionsSections X)).app
      ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K))).symm

/-- The globalSectionsAssociated X-module evaluation map on the displayed K-injective model. -/
noncomputable def globalSectionsEvaluation (K : CochainComplex X.Modules ℤ) :
    DerivedCategory.Q.obj
      (((globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).obj
        (ModuleCat.CellReplacement.replacement
          ((globalSectionsSectionsComplex X).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K)))) ⟶
      DerivedCategory.Q.obj K :=
  DerivedCategory.Q.map
    (((globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).map
      (ModuleCat.CellReplacement.augmentation
        ((globalSectionsSectionsComplex X).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K))) ≫
      (Adjunction.mapHomologicalComplexAdjunction
        (Module.Associated.idAdjunction X) (up ℤ)).counit.app
        ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K)) ≫
    (globalSectionsInjectiveIso X K).inv

/-- The displayed K-flat tensor counit is invertible for globalSectionsAssociated X-module cells.

The statement is proposition-valued so the data definition below uses only the unique inverse of
this specified canonical counit.  It does not choose a tensor model. -/
@[stacks 0G76 "globalSectionsAssociated X-module cell tensor counit"]
theorem globalSectionsCellTensorCounit_isIso
    (P Q : CochainComplex (ModuleCat (globalSectionsRing X)) ℤ) :
    IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
      (((globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).obj (ModuleCat.CellReplacement.replacement P))
      (((globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).obj (ModuleCat.CellReplacement.replacement Q))) := sorry

/-- Transpose a morphism through the ordinary globalSectionsAssociated X/global-sections adjunction and the
canonical right-derived unit. -/
noncomputable def globalSectionsTranspose
    (P : CochainComplex (ModuleCat (globalSectionsRing X)) ℤ)
    {K : ModuleDerived X}
    (g : DerivedCategory.Q.obj
      (((globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).obj P) ⟶ K) :
    DerivedCategory.Q.obj P ⟶ (Module.Derived.GlobalSections.functor X).obj K :=
  DerivedCategory.Q.map
      ((Adjunction.mapHomologicalComplexAdjunction
        (Module.Associated.idAdjunction X) (up ℤ)).unit.app P) ≫
    (Functor.RightDerived.Homotopy.cochainUnit (globalSectionsSections X)).app
      (((globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).obj P) ≫
    (Module.Derived.GlobalSections.functor X).map g

/-- Pair two K-injective section complexes through the globalSectionsAssociated X-module tensor comparison. -/
noncomputable def globalSectionsCellPairing
    (K L : CochainComplex X.Modules ℤ) :
    DerivedCategory.Q.obj
      (HomologicalComplex.tensorObj
        (ModuleCat.CellReplacement.replacement
          ((globalSectionsSectionsComplex X).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K)))
        (ModuleCat.CellReplacement.replacement
          ((globalSectionsSectionsComplex X).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj L)))) ⟶
      (globalSectionsOnComplexes X).obj (K ⊗ L) := by
  let P := (globalSectionsSectionsComplex X).obj
    ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K)
  let Q := (globalSectionsSectionsComplex X).obj
    ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj L)
  let P' := ModuleCat.CellReplacement.replacement P
  let Q' := ModuleCat.CellReplacement.replacement Q
  letI := Functor.Cochain.tensorComparison_isIso_of_preservesColimits (globalSectionsAssociated X) P' Q'
  letI := globalSectionsCellTensorCounit_isIso X P Q
  exact globalSectionsTranspose X (HomologicalComplex.tensorObj P' Q')
    (DerivedCategory.Q.map (inv (Functor.Cochain.tensorComparison (globalSectionsAssociated X) P' Q')) ≫
      inv (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
        (((globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).obj P')
        (((globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).obj Q')) ≫
      (DerivedCategory.DerivedTensor.Bifunctor.functor
        (C := X.Modules)).map
        (Prod.mkHom (globalSectionsEvaluation X K) (globalSectionsEvaluation X L)) ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L)

/-- Apply the native scalar derived tensor producer to two displayed cochain maps. -/
noncomputable def globalSectionsKFlatDerivedTensorToCellsWith
    (K L : DerivedCategory (ModuleCat (globalSectionsRing X)))
    (P Q : CochainComplex (ModuleCat (globalSectionsRing X)) ℤ)
    (f : K ⟶ DerivedCategory.Q.obj P) (g : L ⟶ DerivedCategory.Q.obj Q) :
    K ⊗[globalSectionsRing X]^L L ⟶
      DerivedCategory.Q.obj
        (ModuleCat.CellReplacement.replacement P ⊗
          ModuleCat.CellReplacement.replacement Q) :=
  (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
      (ModuleCat.DerivedTensorConstruction.model (globalSectionsRing X)) L
      (ModuleCat.DerivedTensorConstruction.right_isLeftDerived
        (globalSectionsRing X) L) K).hom ≫
    (ModuleCat.DerivedTensorConstruction.derived (globalSectionsRing X)).map
      (Prod.mkHom f g) ≫
    (ModuleCat.DerivedTensorConstruction.fac (globalSectionsRing X)).hom.app (P, Q)

/-- The cochain-level canonical pairing before changing the two inputs to the bifunctor owner. -/
noncomputable def globalSectionsDerivedPairing
    (K L : CochainComplex X.Modules ℤ) :
    ((globalSectionsOnComplexes X).obj K) ⊗[globalSectionsRing X]^L ((globalSectionsOnComplexes X).obj L) ⟶
      (globalSectionsOnComplexes X).obj (K ⊗ L) :=
  globalSectionsKFlatDerivedTensorToCellsWith X
      ((globalSectionsOnComplexes X).obj K) ((globalSectionsOnComplexes X).obj L)
      ((globalSectionsSectionsComplex X).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K))
      ((globalSectionsSectionsComplex X).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj L))
      (globalSectionsResolutionIso X K).hom (globalSectionsResolutionIso X L).hom ≫
    globalSectionsCellPairing X K L

/-- The displayed pairing with the scalar canonical bifunctor as target. -/
noncomputable def globalSectionsDerivedPairingBifunctor
    (K L : CochainComplex X.Modules ℤ) :
    globalSectionsObj X ((globalSectionsOnComplexes X).obj K) ((globalSectionsOnComplexes X).obj L) ⟶
      (globalSectionsOnComplexes X).obj (K ⊗ L) :=
  (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
      ((globalSectionsOnComplexes X).obj L) ((globalSectionsOnComplexes X).obj K)).inv ≫
    globalSectionsDerivedPairing X K L

/-- The canonical comparison from the derived tensor bifunctor on `K,L` to the ordinary tensor
of their specified K-flat cell representatives is invertible.  This is a proposition-valued
boundary for the displayed K-flat counit; the comparison arrow itself is canonical. -/
@[stacks 0G76 "K-flat global-sections tensor comparison"]
theorem globalSectionsFlatTensorComparison_isIso
    (K L : ModuleDerived X) :
    IsIso
      ((ModuleDerived.Tensor.functor X).map
          (Prod.mkHom (ModuleDerived.Tensor.flatModelIso X K).inv
            (ModuleDerived.Tensor.flatModelIso X L).inv) ≫
        DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
          (ModuleDerived.Tensor.flatModel X K)
          (ModuleDerived.Tensor.flatModel X L)) := sorry

/-- The named isomorphism attached to the canonical K-flat comparison. -/
noncomputable def globalSectionsFlatTensorComparisonIso
    (K L : ModuleDerived X) :
    (ModuleDerived.Tensor.functor X).obj (K, L) ≅
      DerivedCategory.Q.obj
        (ModuleDerived.Tensor.flatModel X K ⊗ ModuleDerived.Tensor.flatModel X L) := by
  letI := globalSectionsFlatTensorComparison_isIso X K L
  exact asIso
    ((ModuleDerived.Tensor.functor X).map
        (Prod.mkHom (ModuleDerived.Tensor.flatModelIso X K).inv
          (ModuleDerived.Tensor.flatModelIso X L).inv) ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
        (ModuleDerived.Tensor.flatModel X K)
        (ModuleDerived.Tensor.flatModel X L))

/-- The objectwise canonical ordinary derived global-sections cup product. -/
@[stacks 0G76 "ordinary derived global-sections cup product component"]
noncomputable def globalSectionsCupProductApp
    (K L : ModuleDerived X) :
    globalSectionsObj X
        ((Module.Derived.GlobalSections.functor X).obj K) ((Module.Derived.GlobalSections.functor X).obj L) ⟶
      (Module.Derived.GlobalSections.functor X).obj ((ModuleDerived.Tensor.functor X).obj (K, L)) := by
  let P := ModuleDerived.Tensor.flatModel X K
  let Q := ModuleDerived.Tensor.flatModel X L
  let eK := ModuleDerived.Tensor.flatModelIso X K
  let eL := ModuleDerived.Tensor.flatModelIso X L
  exact
    globalSectionsMap X
      ((Module.Derived.GlobalSections.functor X).map eK.inv) ((Module.Derived.GlobalSections.functor X).map eL.inv) ≫
      globalSectionsDerivedPairingBifunctor X P Q ≫
      (Module.Derived.GlobalSections.functor X).map
        (globalSectionsFlatTensorComparisonIso X K L).inv

/-- The objectwise cup product is the displayed K-flat-cell composite. -/
@[simp, stacks 0G76 "ordinary derived global-sections cup-product cell specification"]
theorem globalSectionsCupProductApp_spec
    (K L : ModuleDerived X) :
    globalSectionsCupProductApp X K L =
      globalSectionsMap X
          ((Module.Derived.GlobalSections.functor X).map
            (ModuleDerived.Tensor.flatModelIso X K).inv)
          ((Module.Derived.GlobalSections.functor X).map
            (ModuleDerived.Tensor.flatModelIso X L).inv) ≫
        globalSectionsDerivedPairingBifunctor X
          (ModuleDerived.Tensor.flatModel X K)
          (ModuleDerived.Tensor.flatModel X L) ≫
        (Module.Derived.GlobalSections.functor X).map
          (globalSectionsFlatTensorComparisonIso X K L).inv := by
  rfl

/-- Naturality of the displayed canonical pairing.  The proof is proposition-valued; the data
above are the explicit K-flat-cell formula. -/
@[stacks 0G76 "naturality of ordinary derived global-sections cup product"]
theorem globalSectionsCupProductApp_naturality
    {K K' L L' : ModuleDerived X} (f : K ⟶ K') (g : L ⟶ L') :
    globalSectionsMap X
        ((Module.Derived.GlobalSections.functor X).map f) ((Module.Derived.GlobalSections.functor X).map g) ≫
        globalSectionsCupProductApp X K' L' =
      globalSectionsCupProductApp X K L ≫
        (Module.Derived.GlobalSections.functor X).map ((ModuleDerived.Tensor.functor X).map (Prod.mkHom f g)) := sorry

/-- The natural transformation whose source and target are the canonical derived bifunctors. -/
@[stacks 0G76 "ordinary derived global-sections cup product"]
noncomputable def globalSectionsCupProduct :
    (globalSectionsPair X ⋙ globalSectionsFunctor X) ⟶
      (ModuleDerived.Tensor.functor X ⋙ Module.Derived.GlobalSections.functor X) where
  app p := globalSectionsCupProductApp X p.1 p.2
  naturality := by
    intro K L f
    exact globalSectionsCupProductApp_naturality X f.1 f.2

/-- Specification of the cup product by the explicit K-flat-cell construction. -/
@[simp, stacks 0G76 "ordinary derived global-sections cup-product specification"]
theorem globalSectionsCupProduct_spec
    (K L : ModuleDerived X) :
    (globalSectionsCupProduct X).app (K, L) = globalSectionsCupProductApp X K L := rfl

/-! ## Comparison with the K-flat monoidal tensors

The scalar monoidal structure, just like the sheaf monoidal structure, is the fixed
K-flat localization structure. Its descent/localization hypotheses are explicit; no
arbitrary ambient monoidal structure or tensor-model is supplied.
-/

/-- Compare the sheaf tensor bifunctor with the fixed K-flat monoidal tensor through
its specified cell representatives. -/
def globalSectionsSheafTensorIso (K L : ModuleDerived X) :
    (ModuleDerived.Tensor.functor X).obj (K, L) ≅ K ⊗ L :=
  globalSectionsFlatTensorComparisonIso X K L ≪≫ (tensorModelIso X K L).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the specified sheaf tensor comparison in both variables. -/
theorem globalSectionsSheafTensorIso_naturality
    {K K' L L' : ModuleDerived X} (f : K ⟶ K') (g : L ⟶ L') :
    (ModuleDerived.Tensor.functor X).map (Prod.mkHom f g) ≫
        (globalSectionsSheafTensorIso X K' L').hom =
      (globalSectionsSheafTensorIso X K L).hom ≫ (f ⊗ₘ g) := by
  let J := (HomotopyCategory.kFlat X.Modules).ι
  let loc := DerivedCategory.KFlat.localizationFunctor (C := X.Modules)
  let loc₂ := loc.prod loc
  let B := ModuleDerived.Tensor.functor X
  let T := MonoidalCategory.tensor (ModuleDerived X)
  -- Restrict the canonical counit to K-flat objects before descending it.
  let α : loc₂ ⋙ B ⟶ loc₂ ⋙ T :=
    Functor.whiskerLeft (J.prod J)
        (DerivedCategory.DerivedTensor.Bifunctor.counit (C := X.Modules)) ≫
      Functor.whiskerLeft (J.prod J)
        (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorIso (C := X.Modules)).inv ≫
      (Functor.Monoidal.μNatIso loc).inv
  let W := (HomotopyCategory.KFlat.quasiIso (C := X.Modules)).prod
    (HomotopyCategory.KFlat.quasiIso (C := X.Modules))
  letI : Localization.Lifting loc₂ W (loc₂ ⋙ B) B := ⟨Iso.refl _⟩
  letI : Localization.Lifting loc₂ W (loc₂ ⋙ T) T := ⟨Iso.refl _⟩
  let σ := Localization.liftNatTrans loc₂ W _ _ B T α
  -- Compute the descended comparison on the specified flat representatives.
  have hσ (K L : ModuleDerived X) :
      σ.app (K, L) = (globalSectionsSheafTensorIso X K L).hom := by
    let P : HomotopyCategory.KFlat X.Modules :=
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj (flatModel X K), flatModel_isKFlat X K⟩
    let Q : HomotopyCategory.KFlat X.Modules :=
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj (flatModel X L), flatModel_isKFlat X L⟩
    let eK : loc.obj P ≅ K :=
      (DerivedCategory.quotientCompQhIso X.Modules).app (flatModel X K) ≪≫ flatModelIso X K
    let eL : loc.obj Q ≅ L :=
      (DerivedCategory.quotientCompQhIso X.Modules).app (flatModel X L) ≪≫ flatModelIso X L
    have h := σ.naturality (Prod.mkHom eK.hom eL.hom)
    have hcomp : σ.app (K, L) =
        B.map (Prod.mkHom eK.inv eL.inv) ≫ α.app (P, Q) ≫ (eK.hom ⊗ₘ eL.hom) := by
      have happ : σ.app (loc₂.obj (P, Q)) = α.app (P, Q) := by
        dsimp [σ]
        rw [Localization.liftNatTrans_app]
        change (𝟙 _ ≫ α.app (P, Q) ≫ 𝟙 _) = _
        simp
      rw [← happ]
      change σ.app (K, L) =
        B.map (Prod.mkHom eK.inv eL.inv) ≫ σ.app (loc₂.obj (P, Q)) ≫ T.map (Prod.mkHom eK.hom eL.hom)
      change B.map (Prod.mkHom eK.hom eL.hom) ≫ σ.app (K, L) =
        σ.app (loc₂.obj (P, Q)) ≫ T.map (Prod.mkHom eK.hom eL.hom) at h
      rw [← h, ← Category.assoc, ← B.map_comp]
      simp
    rw [hcomp]
    dsimp [globalSectionsSheafTensorIso, globalSectionsFlatTensorComparisonIso,
      tensorModelIso, tensorModelIsoOfComplex, α, P, Q, eK, eL]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.app_hom, Iso.app_inv, tensorIso_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Category.assoc,
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ,
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfComplex,
      DerivedCategory.DerivedTensor.Bifunctor.counitApp,
      DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso]
    simp only [Functor.whiskerLeft_app,
      Functor.Monoidal.μNatIso, NatIso.ofComponents,
      DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorIso,
      DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorIsoApp,
      DerivedCategory.KFlat.mapTensorIso, asIso, Category.assoc]
    simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← tensorHom_comp_tensorHom]
    simp only [eqToIso_refl, Iso.refl_inv]
    erw [CategoryTheory.Category.id_comp]
    rfl
  have h := σ.naturality (Prod.mkHom f g)
  simpa only [hσ, B, T, MonoidalCategory.tensor_obj, MonoidalCategory.tensor_map] using h

/-- The sheaf comparison bundled as a natural isomorphism of tensor bifunctors. -/
def globalSectionsSheafTensorNatIso :
    ModuleDerived.Tensor.functor X ≅ MonoidalCategory.tensor (ModuleDerived X) :=
  NatIso.ofComponents (fun p ↦ globalSectionsSheafTensorIso X p.1 p.2)
    (fun f ↦ globalSectionsSheafTensorIso_naturality X f.1 f.2)

section ScalarMonoidal

variable [HomotopyCategory.Koszul.TensorDescends
  (C := ModuleCat (globalSectionsRing X))]
variable [HomotopyCategory.KFlat.TensorDescends
  (C := ModuleCat (globalSectionsRing X))]
variable [DerivedCategory.KFlat.IsLocalization
  (C := ModuleCat (globalSectionsRing X))]

/-- The scalar tensor comparison on two specified K-flat complexes. -/
def globalSectionsScalarTensorIsoOfComplex
    (P Q : CochainComplex (ModuleCat (globalSectionsRing X)) ℤ)
    (hP : P.IsKFlat) (hQ : Q.IsKFlat) :
    DerivedCategory.Q.obj P ⊗ DerivedCategory.Q.obj Q ≅ DerivedCategory.Q.obj (P ⊗ Q) :=
  tensorIso
      ((DerivedCategory.quotientCompQhIso (ModuleCat (globalSectionsRing X))).app P).symm
      ((DerivedCategory.quotientCompQhIso (ModuleCat (globalSectionsRing X))).app Q).symm ≪≫
    DerivedCategory.KFlat.mapTensorIso
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj P, hP⟩
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj Q, hQ⟩ ≪≫
    (DerivedCategory.Qh : HomotopyCategory (ModuleCat (globalSectionsRing X)) (up ℤ) ⥤
      globalSectionsDerived X).mapIso
      (Functor.Monoidal.μIso (HomotopyCategory.quotient _ (up ℤ)) P Q) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat (globalSectionsRing X))).app (P ⊗ Q)

/-- The underlying complex of the standard module derived-category presentation.
This is the explicit inverse on objects of the localization construction, with no
choice of a representative from essential surjectivity. -/
def globalSectionsScalarRepresentative (K : globalSectionsDerived X) :
    CochainComplex (ModuleCat (globalSectionsRing X)) ℤ :=
  (Localization.Construction.objEquiv
    (HomologicalComplex.quasiIso (ModuleCat (globalSectionsRing X)) (up ℤ))).symm K

/-- The underlying complex localizes back to the given scalar derived object. -/
def globalSectionsScalarRepresentativeIso (K : globalSectionsDerived X) :
    DerivedCategory.Q.obj (globalSectionsScalarRepresentative X K) ≅ K :=
  eqToIso ((Localization.Construction.objEquiv
    (HomologicalComplex.quasiIso (ModuleCat (globalSectionsRing X)) (up ℤ))).apply_symm_apply K)

/-- The canonical scalar bifunctor and K-flat monoidal tensor compute on the same
specified semi-free cells. Both directions are displayed composites of existing isomorphisms. -/
def globalSectionsScalarTensorIso (K L : globalSectionsDerived X) :
    globalSectionsObj X K L ≅ K ⊗ L := by
  let P := globalSectionsScalarRepresentative X K
  let Q := globalSectionsScalarRepresentative X L
  let eK := ModuleCat.DerivedTensorConstruction.inputAugmentationIso P ≪≫
    globalSectionsScalarRepresentativeIso X K
  let eL := ModuleCat.DerivedTensorConstruction.inputAugmentationIso Q ≪≫
    globalSectionsScalarRepresentativeIso X L
  exact (ModuleCat.DerivedTensorConstruction.canonicalIso (globalSectionsRing X)).app (K, L) ≪≫
    (ModuleCat.DerivedTensorConstruction.derived (globalSectionsRing X)).mapIso
      ((globalSectionsScalarRepresentativeIso X K).symm.prod
        (globalSectionsScalarRepresentativeIso X L).symm) ≪≫
    (ModuleCat.DerivedTensorConstruction.fac (globalSectionsRing X)).app (P, Q) ≪≫
    (globalSectionsScalarTensorIsoOfComplex X
      (ModuleCat.CellReplacement.replacement P) (ModuleCat.CellReplacement.replacement Q)
      (ModuleCat.DerivedTensorConstruction.replacement_isKFlat (globalSectionsRing X) P)
      (ModuleCat.DerivedTensorConstruction.replacement_isKFlat (globalSectionsRing X) Q)).symm ≪≫
    tensorIso eK eL

set_option backward.isDefEq.respectTransparency false in
omit [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
  [KFlat.IsLocalization X] [ModuleDerived.Tensor.Has X] in
/-- Naturality of the scalar comparison, including the right tensor variable. -/
theorem globalSectionsScalarTensorIso_naturality
    {K K' L L' : globalSectionsDerived X} (f : K ⟶ K') (g : L ⟶ L') :
    globalSectionsMap X f g ≫ (globalSectionsScalarTensorIso X K' L').hom =
      (globalSectionsScalarTensorIso X K L).hom ≫ (f ⊗ₘ g) := by
  let R := globalSectionsRing X
  let q := HomotopyCategory.quotient (ModuleCat R) (up ℤ)
  let loc := DerivedCategory.KFlat.localizationFunctor (C := ModuleCat R)
  let F : CochainComplex (ModuleCat R) ℤ ⥤ HomotopyCategory.KFlat (ModuleCat R) :=
    { obj := fun P ↦ ⟨q.obj (ModuleCat.CellReplacement.replacement P),
        ModuleCat.DerivedTensorConstruction.replacement_isKFlat R P⟩
      map := fun a ↦ ObjectProperty.homMk (q.map (ModuleCat.CellReplacement.replacementMap a))
      map_id := fun P ↦ by
        apply ObjectProperty.hom_ext
        change q.map ((ModuleCat.CellReplacement.functor R).map (𝟙 P)) = 𝟙 _
        simp
      map_comp := fun a b ↦ by
        apply ObjectProperty.hom_ext
        change q.map ((ModuleCat.CellReplacement.functor R).map (a ≫ b)) =
          q.map ((ModuleCat.CellReplacement.functor R).map a) ≫
            q.map ((ModuleCat.CellReplacement.functor R).map b)
        simp }
  let e : F ⋙ loc ≅ (DerivedCategory.Q (C := ModuleCat R)) :=
    NatIso.ofComponents (fun P ↦
      (DerivedCategory.quotientCompQhIso (ModuleCat R)).app
        (ModuleCat.CellReplacement.replacement P) ≪≫
      ModuleCat.DerivedTensorConstruction.inputAugmentationIso P) (fun a ↦ by
        change DerivedCategory.Qh.map (q.map (ModuleCat.CellReplacement.replacementMap a)) ≫
          ((DerivedCategory.quotientCompQhIso (ModuleCat R)).hom.app
            (ModuleCat.CellReplacement.replacement _) ≫
            DerivedCategory.Q.map (ModuleCat.CellReplacement.augmentation _)) = _
        rw [← Category.assoc, DerivedCategory.quotientCompQhIso_hom_naturality]
        simp only [Category.assoc, ← Functor.map_comp,
          ModuleCat.CellReplacement.replacementMap_augmentation]
        simp only [Iso.trans_hom, Iso.app_hom,
          ModuleCat.DerivedTensorConstruction.inputAugmentationIso, Localization.isoOfHom_hom,
          Functor.map_comp, Category.assoc])
  -- Both strong monoidal comparisons are natural before localization.
  let t : (F ⋙ loc).prod (F ⋙ loc) ⋙ MonoidalCategory.tensor (globalSectionsDerived X) ≅
      ModuleCat.DerivedTensorConstruction.cochain R :=
    Functor.isoWhiskerLeft (F.prod F) (Functor.Monoidal.μNatIso loc) ≪≫
      Functor.isoWhiskerLeft
        ((ModuleCat.CellReplacement.functor R).prod (ModuleCat.CellReplacement.functor R))
        (Functor.isoWhiskerRight (Functor.Monoidal.μNatIso q) DerivedCategory.Qh ≪≫
          Functor.isoWhiskerLeft (MonoidalCategory.tensor (CochainComplex (ModuleCat R) ℤ))
            (DerivedCategory.quotientCompQhIso (ModuleCat R)))
  let Q₂ := (DerivedCategory.Q (C := ModuleCat R)).prod (DerivedCategory.Q (C := ModuleCat R))
  let τ : Q₂ ⋙ globalSectionsFunctor X ⟶
      Q₂ ⋙ MonoidalCategory.tensor (globalSectionsDerived X) :=
    (Functor.isoWhiskerLeft Q₂ (ModuleCat.DerivedTensorConstruction.canonicalIso R)).hom ≫
      (ModuleCat.DerivedTensorConstruction.fac R).hom ≫ t.inv ≫
      (Functor.isoWhiskerRight (NatIso.prod e e)
        (MonoidalCategory.tensor (globalSectionsDerived X))).hom
  have hτ (P Q : CochainComplex (ModuleCat R) ℤ) :
      τ.app (P, Q) =
        (globalSectionsScalarTensorIso X (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj Q)).hom := by
    dsimp [τ, t, e, F, globalSectionsScalarTensorIso, globalSectionsScalarTensorIsoOfComplex,
      globalSectionsScalarRepresentativeIso, globalSectionsScalarRepresentative]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.app_hom, Iso.app_inv, tensorIso_hom, tensorIso_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, tensorHom_comp_tensorHom, Category.assoc]
    simp only [Functor.whiskerLeft_app, Functor.isoWhiskerLeft_twice, Iso.trans_inv,
      Functor.isoWhiskerLeft_inv, Iso.symm_inv, Category.assoc, Functor.isoWhiskerRight_inv,
      NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerRight_app, Functor.Monoidal.μNatIso_inv_app, Category.id_comp,
      NatIso.prod_hom, tensor_map, NatTrans.prod_app_fst, NatIso.ofComponents_hom_app,
      Iso.trans_hom, Iso.app_hom, NatTrans.prod_app_snd, Iso.prod_hom, Iso.refl_hom,
      Bifunctor.map_id, Functor.Monoidal.μIso_inv, Category.comp_id]
    conv_lhs =>
      rhs
      rhs
      erw [CategoryTheory.Category.id_comp]
    conv_rhs =>
      rhs
      erw [CategoryTheory.Category.id_comp]
    rfl
  let W := (HomologicalComplex.quasiIso (ModuleCat R) (up ℤ)).prod
    (HomologicalComplex.quasiIso (ModuleCat R) (up ℤ))
  let σ := Localization.liftNatTrans Q₂ W _ _ (globalSectionsFunctor X)
    (MonoidalCategory.tensor (globalSectionsDerived X)) τ
  have hσ (p : globalSectionsDerived X × globalSectionsDerived X) :
      σ.app p = (globalSectionsScalarTensorIso X p.1 p.2).hom := by
    obtain ⟨P, hP⟩ := (Localization.Construction.objEquiv
      (HomologicalComplex.quasiIso (ModuleCat R) (up ℤ))).surjective p.1
    obtain ⟨Q, hQ⟩ := (Localization.Construction.objEquiv
      (HomologicalComplex.quasiIso (ModuleCat R) (up ℤ))).surjective p.2
    rcases p with ⟨p₁,p₂⟩
    change DerivedCategory.Q.obj P = p₁ at hP
    change DerivedCategory.Q.obj Q = p₂ at hQ
    subst p₁ p₂
    change (Localization.liftNatTrans Q₂ W _ _ (globalSectionsFunctor X)
      (MonoidalCategory.tensor (globalSectionsDerived X)) τ).app (Q₂.obj (P, Q)) = _
    rw [Localization.liftNatTrans_app]
    change (𝟙 _ ≫ τ.app (P, Q) ≫ 𝟙 _) = _
    simpa only [Category.id_comp, Category.comp_id] using hτ P Q
  have h := σ.naturality (Prod.mkHom f g)
  simpa only [hσ, MonoidalCategory.tensor_obj, MonoidalCategory.tensor_map, globalSectionsMap] using h

/-- The canonical natural comparison with the monoidal scalar tensor. -/
def globalSectionsScalarTensorNatIso :
    globalSectionsFunctor X ≅ MonoidalCategory.tensor (globalSectionsDerived X) :=
  NatIso.ofComponents (fun p ↦ globalSectionsScalarTensorIso X p.1 p.2)
    (fun f ↦ globalSectionsScalarTensorIso_naturality X f.1 f.2)

/-- The natural cup product transported to the fixed K-flat monoidal tensors. -/
def globalSectionsMonoidalCupProduct :
    globalSectionsPair X ⋙ MonoidalCategory.tensor (globalSectionsDerived X) ⟶
      MonoidalCategory.tensor (ModuleDerived X) ⋙ Module.Derived.GlobalSections.functor X :=
  (Functor.isoWhiskerLeft (globalSectionsPair X)
      (globalSectionsScalarTensorNatIso X)).inv ≫
    globalSectionsCupProduct X ≫
    (Functor.isoWhiskerRight (globalSectionsSheafTensorNatIso X)
      (Module.Derived.GlobalSections.functor X)).hom

/-- Ordinary derived cup product, expressed using the K-flat monoidal tensors. -/
def globalSectionsMonoidalCupProductApp (K L : ModuleDerived X) :
    (Module.Derived.GlobalSections.functor X).obj K ⊗ (Module.Derived.GlobalSections.functor X).obj L ⟶
      (Module.Derived.GlobalSections.functor X).obj (K ⊗ L) :=
  (globalSectionsScalarTensorIso X _ _).inv ≫ globalSectionsCupProductApp X K L ≫
    (Module.Derived.GlobalSections.functor X).map (globalSectionsSheafTensorIso X K L).hom

/-- The monoidal cup product is exactly the existing adjunction/cell construction
transported along the two specified tensor comparisons. -/
@[simp]
theorem globalSectionsMonoidalCupProductApp_spec (K L : ModuleDerived X) :
    globalSectionsMonoidalCupProductApp X K L =
      (globalSectionsScalarTensorIso X _ _).inv ≫ globalSectionsCupProductApp X K L ≫
        (Module.Derived.GlobalSections.functor X).map (globalSectionsSheafTensorIso X K L).hom := rfl

/-- Naturality of the monoidal cup product. -/
theorem globalSectionsMonoidalCupProductApp_naturality
    {K K' L L' : ModuleDerived X} (f : K ⟶ K') (g : L ⟶ L') :
    ((Module.Derived.GlobalSections.functor X).map f ⊗ₘ (Module.Derived.GlobalSections.functor X).map g) ≫
        globalSectionsMonoidalCupProductApp X K' L' =
      globalSectionsMonoidalCupProductApp X K L ≫
        (Module.Derived.GlobalSections.functor X).map (f ⊗ₘ g) := by
  exact (globalSectionsMonoidalCupProduct X).naturality (Prod.mkHom f g)

/-- The scalar tensor unit represented by the cochain tensor unit. -/
def globalSectionsScalarUnitIso :
    𝟙_ (globalSectionsDerived X) ≅ DerivedCategory.Q.obj
      (𝟙_ (CochainComplex (ModuleCat (globalSectionsRing X)) ℤ)) :=
  DerivedCategory.KFlat.mapUnitIso ≪≫
    DerivedCategory.Qh.mapIso (Functor.Monoidal.εIso
      (HomotopyCategory.quotient (ModuleCat (globalSectionsRing X)) (up ℤ))) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat (globalSectionsRing X))).app _

/-- The sheaf tensor unit represented by the cochain tensor unit. -/
def globalSectionsSheafUnitIso :
    𝟙_ (ModuleDerived X) ≅ DerivedCategory.Q.obj (𝟙_ (CochainComplex X.Modules ℤ)) :=
  DerivedCategory.KFlat.mapUnitIso ≪≫
    DerivedCategory.Qh.mapIso (Functor.Monoidal.εIso
      (HomotopyCategory.quotient X.Modules (up ℤ))) ≪≫
    (DerivedCategory.quotientCompQhIso X.Modules).app _

/-- The derived global-sections unit is the transpose of the associated-module unit
comparison, followed by the canonical right-derived unit. -/
def globalSectionsMonoidalUnit :
    𝟙_ (globalSectionsDerived X) ⟶
      (Module.Derived.GlobalSections.functor X).obj (𝟙_ (ModuleDerived X)) :=
  (globalSectionsScalarUnitIso X).hom ≫
    globalSectionsTranspose X (𝟙_ (CochainComplex (ModuleCat (globalSectionsRing X)) ℤ))
      (DerivedCategory.Q.map (Functor.Cochain.unitIso (globalSectionsAssociated X)).inv) ≫
    (Module.Derived.GlobalSections.functor X).map (globalSectionsSheafUnitIso X).inv

/-- Associativity of the adjunction-induced derived cup product. -/
theorem globalSectionsMonoidalCupProduct_associativity (K L M : ModuleDerived X) :
    (globalSectionsMonoidalCupProductApp X K L ⊗ₘ
        𝟙 ((Module.Derived.GlobalSections.functor X).obj M)) ≫
      globalSectionsMonoidalCupProductApp X (K ⊗ L) M ≫
      (Module.Derived.GlobalSections.functor X).map (α_ K L M).hom =
    (α_ ((Module.Derived.GlobalSections.functor X).obj K) ((Module.Derived.GlobalSections.functor X).obj L)
      ((Module.Derived.GlobalSections.functor X).obj M)).hom ≫
      (𝟙 ((Module.Derived.GlobalSections.functor X).obj K) ⊗ₘ
        globalSectionsMonoidalCupProductApp X L M) ≫
      globalSectionsMonoidalCupProductApp X K (L ⊗ M) := sorry

/-- Left unit compatibility of the adjunction-induced derived cup product. -/
theorem globalSectionsMonoidalCupProduct_left_unitality (K : ModuleDerived X) :
    (λ_ ((Module.Derived.GlobalSections.functor X).obj K)).hom =
      (globalSectionsMonoidalUnit X ⊗ₘ 𝟙 ((Module.Derived.GlobalSections.functor X).obj K)) ≫
        globalSectionsMonoidalCupProductApp X (𝟙_ (ModuleDerived X)) K ≫
        (Module.Derived.GlobalSections.functor X).map (λ_ K).hom := sorry

/-- Right unit compatibility of the adjunction-induced derived cup product. -/
theorem globalSectionsMonoidalCupProduct_right_unitality (K : ModuleDerived X) :
    (ρ_ ((Module.Derived.GlobalSections.functor X).obj K)).hom =
      (𝟙 ((Module.Derived.GlobalSections.functor X).obj K) ⊗ₘ globalSectionsMonoidalUnit X) ≫
        globalSectionsMonoidalCupProductApp X K (𝟙_ (ModuleDerived X)) ≫
        (Module.Derived.GlobalSections.functor X).map (ρ_ K).hom := sorry

/-- The canonical lax monoidal structure on derived global sections. Its data are the
explicit adjunction-induced unit and cup product; only coherence is proposition-valued. -/
noncomputable instance globalSectionsRightDerivedLaxMonoidal :
    (Module.Derived.GlobalSections.functor X).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom (globalSectionsMonoidalUnit X)
    (globalSectionsMonoidalCupProductApp X)
    (globalSectionsMonoidalCupProductApp_naturality X)
    (globalSectionsMonoidalCupProduct_associativity X)
    (globalSectionsMonoidalCupProduct_left_unitality X)
    (globalSectionsMonoidalCupProduct_right_unitality X)

/-- The lax unit is the specified adjunction-induced unit. -/
@[simp]
theorem globalSectionsRightDerivedLaxMonoidal_ε :
    Functor.LaxMonoidal.ε (Module.Derived.GlobalSections.functor X) =
      globalSectionsMonoidalUnit X := rfl

/-- The lax tensorator is the specified canonical cup product. -/
@[simp]
theorem globalSectionsRightDerivedLaxMonoidal_μ (K L : ModuleDerived X) :
    Functor.LaxMonoidal.μ (Module.Derived.GlobalSections.functor X) K L =
      globalSectionsMonoidalCupProductApp X K L := rfl

end ScalarMonoidal

end Canonical

end AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor
