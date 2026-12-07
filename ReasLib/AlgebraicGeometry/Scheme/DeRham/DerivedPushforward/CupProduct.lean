module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DifferentialGradedAlgebra
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Naturality
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.Algebra.Category.ModuleCat.Graded.Colimits
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open RingedSite.Hom
open RingedSite.Hom.ModuleSections
open scoped DerivedTensorProduct

-- Pin the existing coefficient-module derived category used by ModuleDerived and Qh.
attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.DerivedPushforward

-- Pin the ring-level graded tensor laws before specializing to rings of coefficient sections.
local instance moduleGradedTensorLeft {R : Type u} [CommRing R] :
    ∀ G₁ G₂ G₃ : GradedObject ℤ (ModuleCat.{u} R),
      GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃ :=
  fun _ _ _ ↦ ModuleCat.gradedHasGoodTensorLeft _ _ _

local instance moduleGradedTensorRight {R : Type u} [CommRing R] :
    ∀ G₁ G₂ G₃ : GradedObject ℤ (ModuleCat.{u} R),
      GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃ :=
  fun _ _ _ ↦ ModuleCat.gradedHasGoodTensorRight _ _ _

local instance moduleGradedTensorFour {R : Type u} [CommRing R] :
    ∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (ModuleCat.{u} R),
      GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄ :=
  fun _ _ _ _ ↦ ModuleCat.gradedHasTensorFourExt _ _ _ _

section RestrictionTensorator

-- Use the plain-module presentation while elaborating the ring-polymorphic comparison.
attribute [local instance] ModuleCat.hasDerivedCategory ModuleCat.monoidalCategory

/-- The canonical derived restriction tensorator, adjoint to scalar extension's tensor
comparison followed by the two counits. All arrows are the specified extension/restriction
adjunction maps; no inverse to a derived-to-ordinary comparison is used. -/
noncomputable def restrictionDerivedTensorator
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (K L : DerivedCategory (ModuleCat.{u} S)) :
    (ModuleCat.derivedRestrictionOfScalars σ).obj K ⊗[R]^L
        (ModuleCat.derivedRestrictionOfScalars σ).obj L ⟶
      (ModuleCat.derivedRestrictionOfScalars σ).obj (K ⊗[S]^L L) :=
  let E := ModuleCat.DerivedExtension.Tensor.extension σ
  let F := ModuleCat.derivedRestrictionOfScalars σ
  let adj := ModuleCat.derivedExtensionRestrictionAdjunction σ
  let FK := F.obj K
  let FL := F.obj L
  adj.unit.app (FK ⊗[R]^L FL) ≫
    F.map
      (E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp FL FK).hom ≫
        ModuleCat.DerivedExtension.Tensor.nativeComparisonApp σ FK FL ≫
        DerivedCategory.DerivedTensor.Bifunctor.functor.map
          (Prod.mkHom (adj.counit.app K) (adj.counit.app L)) ≫
        (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp L K).inv)

/-- The specified restriction tensorator has precisely the prescribed adjoint transpose.
This computes the existing mate, including its fixed-right/bifunctor comparisons. -/
theorem restrictionDerivedTensorator_counit
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (K L : DerivedCategory (ModuleCat.{u} S)) :
    let E := ModuleCat.DerivedExtension.Tensor.extension σ
    let F := ModuleCat.derivedRestrictionOfScalars σ
    let adj := ModuleCat.derivedExtensionRestrictionAdjunction σ
    E.map (restrictionDerivedTensorator σ K L) ≫ adj.counit.app (K ⊗[S]^L L) =
      E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp (F.obj L) (F.obj K)).hom ≫
        ModuleCat.DerivedExtension.Tensor.comparisonApp σ (F.obj K) (F.obj L) ≫
        DerivedCategory.DerivedTensor.Bifunctor.functor.map
          (Prod.mkHom (adj.counit.app K) (adj.counit.app L)) ≫
        (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp L K).inv := by
  apply ((ModuleCat.derivedExtensionRestrictionAdjunction σ).eq_unit_comp_map_iff _ _).mp
  simp only [restrictionDerivedTensorator,
    ModuleCat.DerivedExtension.Tensor.nativeComparisonApp_eq]
  rfl

/-- Restriction mate using the tensor comparison of the displayed left-derived witness. -/
noncomputable def restrictionDerivedTensoratorOf
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} σ)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)))
    (K L : DerivedCategory (ModuleCat.{u} S)) :
    (ModuleCat.derivedRestrictionOfScalars σ).obj K ⊗[R]^L
        (ModuleCat.derivedRestrictionOfScalars σ).obj L ⟶
      (ModuleCat.derivedRestrictionOfScalars σ).obj (K ⊗[S]^L L) :=
  let E := ModuleCat.DerivedExtension.Tensor.extension σ
  let F := ModuleCat.derivedRestrictionOfScalars σ
  let adj := ModuleCat.derivedExtensionRestrictionAdjunction σ
  let FK := F.obj K
  let FL := F.obj L
  adj.unit.app (FK ⊗[R]^L FL) ≫
    F.map
      (E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp FL FK).hom ≫
        (ModuleCat.DerivedExtension.Tensor.Independent.Derived.alignedComparisonIsoApp σ w FK FL).hom ≫
        DerivedCategory.DerivedTensor.Bifunctor.functor.map
          (Prod.mkHom (adj.counit.app K) (adj.counit.app L)) ≫
        (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp L K).inv)

theorem restrictionDerivedTensoratorOf_eq
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} σ)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)))
    (K L : DerivedCategory (ModuleCat.{u} S)) :
    restrictionDerivedTensoratorOf σ w K L = restrictionDerivedTensorator σ K L := by
  unfold restrictionDerivedTensoratorOf restrictionDerivedTensorator
  dsimp only
  simp only [ModuleCat.DerivedExtension.Tensor.nativeComparisonApp_eq]
  rw [ModuleCat.DerivedExtension.Tensor.Independent.Derived.alignedComparisonIsoApp_eq_legacy]
  rfl

theorem restrictionDerivedTensoratorOf_counit
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} σ)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)))
    (K L : DerivedCategory (ModuleCat.{u} S)) :
    let E := ModuleCat.DerivedExtension.Tensor.extension σ
    let F := ModuleCat.derivedRestrictionOfScalars σ
    let adj := ModuleCat.derivedExtensionRestrictionAdjunction σ
    E.map (restrictionDerivedTensoratorOf σ w K L) ≫ adj.counit.app (K ⊗[S]^L L) =
      E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp (F.obj L) (F.obj K)).hom ≫
        (ModuleCat.DerivedExtension.Tensor.Independent.Derived.alignedComparisonIsoApp
          σ w (F.obj K) (F.obj L)).hom ≫
        DerivedCategory.DerivedTensor.Bifunctor.functor.map
          (Prod.mkHom (adj.counit.app K) (adj.counit.app L)) ≫
        (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp L K).inv := by
  exact ((ModuleCat.derivedExtensionRestrictionAdjunction σ).eq_unit_comp_map_iff _ _).mp rfl

section RestrictionCochains

open CategoryTheory.ModuleCat.DerivedExtension.Tensor

variable {R S : Type u} [CommRing R] [CommRing S]

attribute [local instance] ModuleCat.cochainMonoidalCategory ModuleCat.homotopyMonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem restrictionDerivedTensorator_unit_counit (σ : R →+* S) (A : CochainComplex (ModuleCat.{u} S) ℤ) :
    (extension σ).map ((ModuleCat.derivedRestrictionComplexUnit.{u, u} σ).app A) ≫
      (ModuleCat.derivedExtensionRestrictionAdjunction.{u, u} σ).counit.app
        (DerivedCategory.Q.obj A) =
    (ModuleCat.derivedExtensionComplexCounit.{u, u} σ).app ((RestrictionCohomology.map σ).obj A) ≫
      DerivedCategory.Q.map ((Adjunction.mapHomologicalComplexAdjunction
        (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)).counit.app A) := by
  first
  | exact ModuleCat.derivedExtensionCounitExplicit_fac σ A
  | exact (Adjunction.mapHomologicalComplexAdjunction
      (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)).derivedε_fac_app
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (up ℤ))
      (ModuleCat.derivedExtensionComplexCounit.{u, u} σ)
      (ModuleCat.derivedRestrictionComplexUnit.{u, u} σ) A

private theorem restrictionDerivedTensorator_cochain_transpose (σ : R →+* S) (A B : CochainComplex (ModuleCat.{u} S) ℤ) :
    let E := extension σ
    let F := ModuleCat.derivedRestrictionOfScalars.{u, u} σ
    let adj := ModuleCat.derivedExtensionRestrictionAdjunction.{u, u} σ
    let G := RestrictionCohomology.map σ
    let β := ModuleCat.derivedRestrictionComplexUnit.{u, u} σ
    let ε := (Adjunction.mapHomologicalComplexAdjunction
      (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)).counit
    E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom (β.app A) (β.app B) ≫
        restrictionDerivedTensorator σ (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) ≫
        F.map ((DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
            (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj A)).hom ≫
          DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B)) ≫
      adj.counit.app (DerivedCategory.Q.obj (A ⊗ B)) =
    E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        (DerivedCategory.Q.obj (G.obj B)) (DerivedCategory.Q.obj (G.obj A))).hom ≫
      comparisonApp σ (DerivedCategory.Q.obj (G.obj A)) (DerivedCategory.Q.obj (G.obj B)) ≫
      (derivedTensor S).map (Prod.mkHom
        ((ModuleCat.derivedExtensionComplexCounit.{u, u} σ).app (G.obj A) ≫ DerivedCategory.Q.map (ε.app A))
        ((ModuleCat.derivedExtensionComplexCounit.{u, u} σ).app (G.obj B) ≫ DerivedCategory.Q.map (ε.app B))) ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B := by
  dsimp only
  let E := extension σ
  let F := ModuleCat.derivedRestrictionOfScalars.{u, u} σ
  let adj := ModuleCat.derivedExtensionRestrictionAdjunction.{u, u} σ
  let G := RestrictionCohomology.map σ
  let β := ModuleCat.derivedRestrictionComplexUnit.{u, u} σ
  let d := (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
    (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj A)).hom ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B
  have hβ : E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom (β.app A) (β.app B)) ≫
      E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        (F.obj (DerivedCategory.Q.obj B)) (F.obj (DerivedCategory.Q.obj A))).hom =
    E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        (DerivedCategory.Q.obj (G.obj B)) (DerivedCategory.Q.obj (G.obj A))).hom ≫
      E.map ((derivedTensor R).map (Prod.mkHom (β.app A) (β.app B))) := by
    let r := DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
      (F.obj (DerivedCategory.Q.obj B)) (F.obj (DerivedCategory.Q.obj A))
    let t := DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
      (DerivedCategory.Q.obj (G.obj B)) (DerivedCategory.Q.obj (G.obj A))
    change E.map (t.hom ≫ (derivedTensor R).map (Prod.mkHom (β.app A) (β.app B)) ≫ r.inv) ≫
      E.map r.hom = E.map t.hom ≫ E.map _
    rw [← E.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  change E.map (DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom (β.app A) (β.app B) ≫
      restrictionDerivedTensorator σ (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) ≫
      F.map d) ≫ adj.counit.app (DerivedCategory.Q.obj (A ⊗ B)) = _
  simp only [E.map_comp, Category.assoc]
  erw [adj.counit.naturality d]
  rw [reassoc_of% (restrictionDerivedTensorator_counit σ
    (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B))]
  simp only [d, Functor.id_map, Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [reassoc_of% hβ]
  erw [reassoc_of% ((comparison σ).naturality (Prod.mkHom (β.app A) (β.app B)))]
  rw [← (derivedTensor S).map_comp_assoc]
  change _ ≫ _ ≫ (derivedTensor S).map
    (Prod.mkHom (E.map (β.app A) ≫ adj.counit.app (DerivedCategory.Q.obj A))
      (E.map (β.app B) ≫ adj.counit.app (DerivedCategory.Q.obj B))) ≫ _ = _
  rw [restrictionDerivedTensorator_unit_counit, restrictionDerivedTensorator_unit_counit]
  simp only [Functor.id_map, Category.assoc, Iso.inv_hom_id_assoc]
  all_goals rfl

private theorem restrictionDerivedTensorator_ordinary_transpose (σ : R →+* S) (A B : CochainComplex (ModuleCat.{u} S) ℤ) :
    let E := extension σ
    let G := RestrictionCohomology.map σ
    let β := ModuleCat.derivedRestrictionComplexUnit.{u, u} σ
    let ε := (Adjunction.mapHomologicalComplexAdjunction
      (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)).counit
    let γ := RestrictionCohomology.tensorator σ A B
    let d := (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        (DerivedCategory.Q.obj (G.obj B)) (DerivedCategory.Q.obj (G.obj A))).hom ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ (G.obj A) (G.obj B)
    E.map (d ≫ DerivedCategory.Q.map γ ≫ β.app (A ⊗ B)) ≫
      (ModuleCat.derivedExtensionRestrictionAdjunction.{u, u} σ).counit.app
        (DerivedCategory.Q.obj (A ⊗ B)) =
    E.map d ≫ (ModuleCat.derivedExtensionComplexCounit.{u, u} σ).app (G.obj A ⊗ G.obj B) ≫
      DerivedCategory.Q.map
        (((ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)).map γ) ≫
      DerivedCategory.Q.map (ε.app (A ⊗ B)) := by
  dsimp only
  simp only [Functor.map_comp, Category.assoc]
  erw [restrictionDerivedTensorator_unit_counit σ (A ⊗ B)]
  erw [reassoc_of% ((ModuleCat.derivedExtensionComplexCounit.{u, u} σ).naturality
    (RestrictionCohomology.tensorator σ A B))]


/-- The existing derived restriction mate computes the ordinary restriction tensorator after
both canonical tensor counits. This holds for arbitrary complexes, without flatness. -/
@[reassoc]
theorem restrictionDerivedTensorator_cochain (σ : R →+* S) (A B : CochainComplex (ModuleCat.{u} S) ℤ) :
    let F := ModuleCat.derivedRestrictionOfScalars.{u, u} σ
    let G := RestrictionCohomology.map σ
    let β := ModuleCat.derivedRestrictionComplexUnit.{u, u} σ
    DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom (β.app A) (β.app B) ≫
      restrictionDerivedTensorator σ (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) ≫
      F.map ((DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
          (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj A)).hom ≫
        DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B) =
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        (DerivedCategory.Q.obj (G.obj B)) (DerivedCategory.Q.obj (G.obj A))).hom ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ (G.obj A) (G.obj B) ≫
      DerivedCategory.Q.map (RestrictionCohomology.tensorator σ A B) ≫ β.app (A ⊗ B) := by
  dsimp only
  let adj := ModuleCat.derivedExtensionRestrictionAdjunction.{u, u} σ
  apply (adj.homEquiv _ _).symm.injective
  change (extension σ).map _ ≫ adj.counit.app (DerivedCategory.Q.obj (A ⊗ B)) =
    (extension σ).map _ ≫ adj.counit.app (DerivedCategory.Q.obj (A ⊗ B))
  rw [restrictionDerivedTensorator_cochain_transpose]
  have h := restrictionDerivedTensorator_ordinary_transpose σ A B
  dsimp only at h
  simp only [Functor.map_comp, Category.assoc] at h
  simp only [Functor.map_comp, Category.assoc]
  rw [h]
  let G := RestrictionCohomology.map σ
  let Ec := (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)
  let ε := (Adjunction.mapHomologicalComplexAdjunction
    (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)).counit
  let α := ModuleCat.derivedExtensionComplexCounit.{u, u} σ
  have hp : Prod.mkHom
      (α.app (G.obj A) ≫ DerivedCategory.Q.map (ε.app A))
      (α.app (G.obj B) ≫ DerivedCategory.Q.map (ε.app B)) =
    Prod.mkHom (α.app (G.obj A)) (α.app (G.obj B)) ≫
      Prod.mkHom (DerivedCategory.Q.map (ε.app A)) (DerivedCategory.Q.map (ε.app B)) := rfl
  rw [hp, (derivedTensor S).map_comp]
  simp only [Category.assoc]
  erw [nativeCohomologyProduct_bifunctorCounit_naturality (ε.app A) (ε.app B)]
  have hc : DerivedCategory.Q.map
      (Functor.Cochain.tensorComparison (ModuleCat.extendScalars σ) (G.obj A) (G.obj B)) ≫
      DerivedCategory.Q.map (Ec.map (RestrictionCohomology.tensorator σ A B)) ≫
      DerivedCategory.Q.map (ε.app (A ⊗ B)) =
    DerivedCategory.Q.map (ε.app A ⊗ₘ ε.app B) := by
    simpa only [Functor.map_comp] using congrArg (fun f => DerivedCategory.Q.map f)
      (RestrictionCohomology.tensorator_counit σ A B)
  rw [← hc]
  erw [reassoc_of% (comparisonApp_cochain_counit σ (G.obj A) (G.obj B))]


private theorem restrictionDerivedHomologyIso_cochain (σ : R →+* S) (A : CochainComplex (ModuleCat.{u} S) ℤ) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map
        ((ModuleCat.derivedRestrictionComplexUnit.{u, u} σ).app A) ≫
      (ModuleCat.RestrictScalars.homologyIso σ (DerivedCategory.Q.obj A) i).hom ≫
      (ModuleCat.restrictScalars σ).map
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).hom.app A) =
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).hom.app
        ((RestrictionCohomology.map σ).obj A) ≫
      (ModuleCat.restrictScalarsHomologyIso σ A i).hom := by
  dsimp only [ModuleCat.RestrictScalars.homologyIso, Functor.MapDerivedCategory.homologyIso,
    ExactFunctor.homologyFunctorIso, ExactFunctor.homologyIso]
  simp only [Iso.app_hom]
  erw [Functor.MapDerivedCategory.homologyFunctorIso_hom_app_Q]
  simp only [Functor.MapDerivedCategory.homologySourceFactors,
    Functor.MapDerivedCategory.homologyTargetFactors, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.comp_id, Category.assoc]
  simp [ModuleCat.derivedRestrictionComplexUnit, ModuleCat.RestrictScalars.exact,
    ← Functor.map_comp_assoc, ← Functor.map_comp]
  all_goals rfl


/-- Naturality of the specified restriction mate in both derived arguments. -/
@[reassoc]
theorem restrictionDerivedTensorator_naturality (σ : R →+* S)
    {K K' L L' : DerivedCategory (ModuleCat.{u} S)} (f : K ⟶ K') (g : L ⟶ L') :
    DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom
        ((ModuleCat.derivedRestrictionOfScalars.{u, u} σ).map f)
        ((ModuleCat.derivedRestrictionOfScalars.{u, u} σ).map g) ≫
      restrictionDerivedTensorator σ K' L' =
    restrictionDerivedTensorator σ K L ≫ (ModuleCat.derivedRestrictionOfScalars.{u, u} σ).map
      (DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom f g) := by
  let E := extension σ
  let F := ModuleCat.derivedRestrictionOfScalars.{u, u} σ
  let adj := ModuleCat.derivedExtensionRestrictionAdjunction.{u, u} σ
  let γ : (F.prod F) ⋙ derivedTensor R ⟶ derivedTensor S ⋙ F :=
    Functor.whiskerLeft ((F.prod F) ⋙ derivedTensor R) adj.unit ≫
      Functor.whiskerRight (Functor.whiskerLeft (F.prod F) (comparison σ)) F ≫
      Functor.whiskerRight
        (Functor.whiskerRight (NatTrans.prod adj.counit adj.counit) (derivedTensor S)) F
  have hγ (A B : DerivedCategory (ModuleCat.{u} S)) :
      (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp (F.obj B) (F.obj A)).hom ≫
        γ.app (A, B) = restrictionDerivedTensorator σ A B ≫
        F.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp B A).hom := by
    let eR := DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp (F.obj B) (F.obj A)
    let eS := DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp B A
    have hη := adj.unit.naturality eR.hom
    dsimp only [Functor.id_map, Functor.comp_map] at hη
    dsimp only [γ, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      restrictionDerivedTensorator]
    simp only [nativeComparisonApp_eq]
    change eR.hom ≫ adj.unit.app _ ≫
        F.map (comparisonApp σ (F.obj A) (F.obj B)) ≫
        F.map ((derivedTensor S).map (Prod.mkHom (adj.counit.app A) (adj.counit.app B))) =
      (adj.unit.app _ ≫ F.map (E.map eR.hom ≫
        comparisonApp σ (F.obj A) (F.obj B) ≫
        (derivedTensor S).map (Prod.mkHom (adj.counit.app A) (adj.counit.app B)) ≫ eS.inv)) ≫
          F.map eS.hom
    simp only [Category.assoc]
    conv_rhs => rw [← F.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [Functor.map_comp, Category.assoc]
    erw [reassoc_of% hη]
    all_goals rfl
  have htR : DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom (F.map f) (F.map g) ≫
      (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp (F.obj L') (F.obj K')).hom =
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp (F.obj L) (F.obj K)).hom ≫
      (derivedTensor R).map (Prod.mkHom (F.map f) (F.map g)) := by
    dsimp only [DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have htS : DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom f g ≫
      (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp L' K').hom =
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp L K).hom ≫
      (derivedTensor S).map (Prod.mkHom f g) := by
    dsimp only [DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have htSF := congrArg (fun a => F.map a) htS
  simp only [Functor.map_comp] at htSF
  haveI : IsIso (F.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp L' K').hom) :=
    inferInstance
  rw [← cancel_mono (F.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp L' K').hom)]
  simp only [Category.assoc]
  rw [← hγ K' L']
  erw [reassoc_of% htR]
  have hn := γ.naturality (Prod.mkHom f g)
  change (derivedTensor R).map (Prod.mkHom (F.map f) (F.map g)) ≫ γ.app (K', L') =
    γ.app (K, L) ≫ F.map ((derivedTensor S).map (Prod.mkHom f g)) at hn
  rw [hn]
  erw [reassoc_of% (hγ K L), htSF]



private theorem restrictionDerivedTensorator_cohomologyProduct_Q (σ : R →+* S) (A B : CochainComplex (ModuleCat.{u} S) ℤ)
    (hA : A.IsKFlat) (i j : ℤ) :
    let F := ModuleCat.derivedRestrictionOfScalars.{u, u} σ
    kFlatDerivedCohomologyProductWith i j (F.obj (DerivedCategory.Q.obj A))
        (F.obj (DerivedCategory.Q.obj B)) ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
        (restrictionDerivedTensorator σ (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)) ≫
      (ModuleCat.RestrictScalars.homologyIso σ
        (DerivedCategory.Q.obj A ⊗[S]^L DerivedCategory.Q.obj B) (i + j)).hom =
    ((ModuleCat.RestrictScalars.homologyIso σ (DerivedCategory.Q.obj A) i).hom ⊗ₘ
      (ModuleCat.RestrictScalars.homologyIso σ (DerivedCategory.Q.obj B) j).hom) ≫
      Functor.LaxMonoidal.μ (ModuleCat.restrictScalars σ)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj (DerivedCategory.Q.obj A))
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) j).obj (DerivedCategory.Q.obj B)) ≫
      (ModuleCat.restrictScalars σ).map
        (kFlatDerivedCohomologyProductWith i j (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)) := by
  dsimp only
  let F := ModuleCat.derivedRestrictionOfScalars.{u, u} σ
  let G := RestrictionCohomology.map σ
  let T := ModuleCat.restrictScalars σ
  let HR := fun n => DerivedCategory.homologyFunctor (ModuleCat.{u} R) n
  let HS := fun n => DerivedCategory.homologyFunctor (ModuleCat.{u} S) n
  let β := ModuleCat.derivedRestrictionComplexUnit.{u, u} σ
  let dS := (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
    (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj A)).hom ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B
  let pre := (HR i).map (β.app A) ⊗ₘ (HR j).map (β.app B)
  let post := T.map ((HS (i + j)).map dS ≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) (i + j)).hom.app (A ⊗ B))
  haveI : IsIso dS := by
    dsimp only [dS]
    rw [← nativeCohomologyProduct_fixedRight_counit A B]
    haveI := ModuleCat.DerivedTensorConstruction.cochainCounitApp_isIso_of_isKFlat
      (R := S) A B hA
    infer_instance
  haveI : IsIso pre := by dsimp [pre]; infer_instance
  haveI : IsIso post := by dsimp [post]; infer_instance
  rw [← cancel_epi pre, ← cancel_mono post]
  have hN : (HR (i + j)).map (F.map dS) ≫
      (ModuleCat.RestrictScalars.homologyIso σ (DerivedCategory.Q.obj (A ⊗ B)) (i + j)).hom =
    (ModuleCat.RestrictScalars.homologyIso σ
      (DerivedCategory.Q.obj A ⊗[S]^L DerivedCategory.Q.obj B) (i + j)).hom ≫
      T.map ((HS (i + j)).map dS) :=
    (Functor.MapDerivedCategory.homologyFunctorIso T (i + j)).hom.naturality dS
  have hR := kFlatDerivedCohomologyProductWith_bifunctor_counit i j (G.obj A) (G.obj B)
  have hS := kFlatDerivedCohomologyProductWith_bifunctor_counit i j A B
  simp only [Functor.map_comp, Category.assoc] at hR
  dsimp only [pre, post]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (kFlatDerivedCohomologyProductWith_naturality i j (β.app A) (β.app B))]
  erw [← reassoc_of% hN]
  rw [← (HR (i + j)).map_comp_assoc, ← (HR (i + j)).map_comp_assoc]
  simp only [Category.assoc]
  rw [restrictionDerivedTensorator_cochain σ A B]
  simp only [(HR (i + j)).map_comp, Category.assoc]
  rw [restrictionDerivedHomologyIso_cochain σ (A ⊗ B) (i + j)]
  erw [reassoc_of% ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).hom.naturality
    (RestrictionCohomology.tensorator σ A B))]
  rw [reassoc_of% hR]
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).app
    (G.obj A ⊗ G.obj B)
  change ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).hom.app (G.obj A) ⊗ₘ
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).hom.app (G.obj B)) ≫
    cochainCohomologyProduct (G.obj A) (G.obj B) i j ≫ e.inv ≫ e.hom ≫
      HomologicalComplex.homologyMap (RestrictionCohomology.tensorator σ A B) (i + j) ≫
      (ModuleCat.restrictScalarsHomologyIso σ (A ⊗ B) (i + j)).hom = _
  rw [e.inv_hom_id_assoc]
  erw [RestrictionCohomology.cochainProduct_tensorator σ A B i j]
  rw [← T.map_comp_assoc, ← T.map_comp]
  simp only [Category.assoc]
  erw [reassoc_of% hS]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, T.map_comp]
  erw [← reassoc_of% (Functor.LaxMonoidal.μ_natural T
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).hom.app A)
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) j).hom.app B))]
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  erw [tensorHom_comp_tensorHom_assoc]
  have ha := restrictionDerivedHomologyIso_cochain σ A i
  have hb := restrictionDerivedHomologyIso_cochain σ B j
  rw [← Category.assoc] at ha hb
  erw [ha, hb]
  have hout : T.map
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) (i + j)).inv.app (A ⊗ B)) ≫
      T.map ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) (i + j)).hom.app
        (A ⊗ B)) = 𝟙 _ :=
    (T.mapIso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) (i + j)).app
      (A ⊗ B))).inv_hom_id
  rw [hout]
  all_goals rfl


/-- Restriction of scalars preserves the specified K-flat derived cohomology product.
The cochain computation uses the actual restriction mate and the canonical tensor counits. -/
theorem restrictionDerivedTensorator_cohomologyProduct
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (K L : DerivedCategory (ModuleCat.{u} S)) (i j : ℤ) :
    let F := ModuleCat.derivedRestrictionOfScalars σ
    kFlatDerivedCohomologyProductWith i j (F.obj K) (F.obj L) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          (restrictionDerivedTensorator σ K L) ≫
        (ModuleCat.RestrictScalars.homologyIso σ (K ⊗[S]^L L) (i + j)).hom =
      ((ModuleCat.RestrictScalars.homologyIso σ K i).hom ⊗ₘ
          (ModuleCat.RestrictScalars.homologyIso σ L j).hom) ≫
        ((ModuleCat.extendRestrictScalarsAdj σ).rightAdjointLaxMonoidal).μ
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj K)
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) j).obj L) ≫
        (ModuleCat.restrictScalars σ).map
          (kFlatDerivedCohomologyProductWith i j K L) := by
  dsimp only
  let F := ModuleCat.derivedRestrictionOfScalars.{u, u} σ
  let T := ModuleCat.restrictScalars σ
  let HR := fun n => DerivedCategory.homologyFunctor (ModuleCat.{u} R) n
  let HS := fun n => DerivedCategory.homologyFunctor (ModuleCat.{u} S) n
  let lhs (C D : DerivedCategory (ModuleCat.{u} S)) :=
    kFlatDerivedCohomologyProductWith i j (F.obj C) (F.obj D) ≫
      (HR (i + j)).map (restrictionDerivedTensorator σ C D) ≫
      (ModuleCat.RestrictScalars.homologyIso σ (C ⊗[S]^L D) (i + j)).hom
  let rhs (C D : DerivedCategory (ModuleCat.{u} S)) :=
    ((ModuleCat.RestrictScalars.homologyIso σ C i).hom ⊗ₘ
      (ModuleCat.RestrictScalars.homologyIso σ D j).hom) ≫
      Functor.LaxMonoidal.μ T ((HS i).obj C) ((HS j).obj D) ≫
      T.map (kFlatDerivedCohomologyProductWith i j C D)
  change lhs K L = rhs K L
  let A := cohomologyProductRepresentative K
  let B := cohomologyProductRepresentative L
  let eA := cohomologyProductRepresentativeIso K
  let eB := cohomologyProductRepresentativeIso L
  let f := eA.hom
  let g := eB.hom
  let pre := (HR i).map (F.map f) ⊗ₘ (HR j).map (F.map g)
  let t := T.map ((HS (i + j)).map (DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom f g))
  haveI : IsIso pre := by dsimp [pre, f, g]; infer_instance
  have hN {C D : DerivedCategory (ModuleCat.{u} S)} (φ : C ⟶ D) (n : ℤ) :
      (HR n).map (F.map φ) ≫ (ModuleCat.RestrictScalars.homologyIso σ D n).hom =
    (ModuleCat.RestrictScalars.homologyIso σ C n).hom ≫ T.map ((HS n).map φ) :=
    (Functor.MapDerivedCategory.homologyFunctorIso T n).hom.naturality φ
  have hρ := congrArg (fun a => (HR (i + j)).map a) (restrictionDerivedTensorator_naturality σ f g)
  simp only [Functor.map_comp] at hρ
  have hleft : pre ≫ lhs K L = lhs (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) ≫ t := by
    dsimp only [pre, lhs, t]
    simp only [Category.assoc]
    rw [reassoc_of% (kFlatDerivedCohomologyProductWith_naturality i j (F.map f) (F.map g))]
    rw [reassoc_of% hρ]
    erw [hN (DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom f g) (i + j)]
  have hright : pre ≫ rhs K L = rhs (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) ≫ t := by
    dsimp only [pre, rhs, t]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
    rw [hN f i, hN g j]
    rw [← tensorHom_comp_tensorHom_assoc]
    erw [reassoc_of% (Functor.LaxMonoidal.μ_natural T ((HS i).map f) ((HS j).map g))]
    rw [← T.map_comp]
    rw [kFlatDerivedCohomologyProductWith_naturality i j f g]
    simp only [T.map_comp, Category.assoc]
    all_goals rfl
  have hQ : lhs (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) =
      rhs (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) :=
    restrictionDerivedTensorator_cohomologyProduct_Q σ A B (cohomologyProductRepresentative_isKFlat K) i j
  apply (cancel_epi pre).mp
  rw [hleft, hright, hQ]

theorem restrictionDerivedTensoratorOf_cohomologyProduct
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} σ)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)))
    (K L : DerivedCategory (ModuleCat.{u} S)) (i j : ℤ) :
    let F := ModuleCat.derivedRestrictionOfScalars σ
    kFlatDerivedCohomologyProductWith i j (F.obj K) (F.obj L) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          (restrictionDerivedTensoratorOf σ w K L) ≫
        (ModuleCat.RestrictScalars.homologyIso σ (K ⊗[S]^L L) (i + j)).hom =
      ((ModuleCat.RestrictScalars.homologyIso σ K i).hom ⊗ₘ
          (ModuleCat.RestrictScalars.homologyIso σ L j).hom) ≫
        ((ModuleCat.extendRestrictScalarsAdj σ).rightAdjointLaxMonoidal).μ
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj K)
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) j).obj L) ≫
        (ModuleCat.restrictScalars σ).map
          (kFlatDerivedCohomologyProductWith i j K L) := by
  rw [restrictionDerivedTensoratorOf_eq]
  exact restrictionDerivedTensorator_cohomologyProduct σ K L i j

end RestrictionCochains

end RestrictionTensorator

variable {X Y S T : Scheme.{u}} (f : X ⟶ Y) (p : X ⟶ S)
  (q : Y ⟶ T) (h : S ⟶ T) (sq : CommSq f p q h)

/-- The commutative square of coefficient sheafed spaces induced by a square of schemes. -/
noncomputable abbrev coefficientSheafedSquare :
    CommSq f.toLRSHom.toShHom p.toLRSHom.toShHom
      q.toLRSHom.toShHom h.toLRSHom.toShHom :=
  sq.map (Scheme.forgetToLocallyRingedSpace ⋙
    LocallyRingedSpace.forgetToSheafedSpace)

variable [(modulePushforward.{u} (RingedSpace.DeRham.baseChangeHom
  (coefficientSheafedSquare f p q h sq))).IsRightAdjoint]
variable [h_derived : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u, u, u, u, u, u}
    (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq)))
  (ModuleQis.{u, u, u, u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))]
variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{u, u, u, u, u, u}
    (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq)))
  (ModuleQis.{u, u, u, u} (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))]
variable [DerivedAdjunction.HasPair.{u}
  (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))]
variable [moduleDerivedMonoidalP : MonoidalCategory
  (ModuleDerived.{u, u, u, u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))]
variable [moduleDerivedMonoidalQ : MonoidalCategory
  (ModuleDerived.{u, u, u, u} (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))]
variable [(modulePullbackDerived.{u, u, u, u, u, u}
  (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))).OplaxMonoidal]
variable [moduleLocalizationLaxMonoidalP : (moduleLocalization.{u, u, u, u}
    (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).LaxMonoidal]
/-- The tensorator for restriction along the coefficient-ring map of the square. -/
noncomputable def globalSectionsRestrictionTensorator (A B : coefficientModules p) :
    CategoryTheory.MonoidalCategory.tensorObj (C := coefficientModules q)
        ((globalSectionsRestriction.{u}
          (RingedSpace.DeRham.baseChangeHom
            (coefficientSheafedSquare f p q h sq))).obj A)
        ((globalSectionsRestriction.{u}
          (RingedSpace.DeRham.baseChangeHom
            (coefficientSheafedSquare f p q h sq))).obj B) ⟶
      (globalSectionsRestriction.{u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).obj
        (CategoryTheory.MonoidalCategory.tensorObj (C := coefficientModules p) A B) :=
  ((ModuleCat.extendRestrictScalarsAdj
    (globalSectionsMap
      (RingedSpace.DeRham.baseChangeHom
        (coefficientSheafedSquare f p q h sq))).hom).rightAdjointLaxMonoidal).μ A B

/-- Wedge multiplication composed with the generic derived-pushforward tensorator for the
supplied coefficient-site monoidal structures. -/
noncomputable def cupProduct :
    (modulePushforwardDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p) ⊗
      (modulePushforwardDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p) ⟶
      (modulePushforwardDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p) :=
  RingedSite.Hom.modulePushforwardDerived.genericCupProduct
      (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))
      (derivedComplex p) (derivedComplex p) ≫
    (modulePushforwardDerived.{u, u, u, u, u, u}
      (RingedSpace.DeRham.baseChangeHom
        (coefficientSheafedSquare f p q h sq))).map (derivedDeRhamMultiplication p)

/-- The relative de Rham cup product is the canonical derived-pushforward tensorator followed
by the image of the derived de Rham multiplication. -/
theorem cupProduct_eq :
    cupProduct f p q h sq =
      RingedSite.Hom.modulePushforwardDerived.genericCupProduct
          (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))
          (derivedComplex p) (derivedComplex p) ≫
        (modulePushforwardDerived.{u, u, u, u, u, u}
          (RingedSpace.DeRham.baseChangeHom
            (coefficientSheafedSquare f p q h sq))).map (derivedDeRhamMultiplication p) := sorry

/-- The canonical relative cup product on the derived direct image of the relative de Rham
complex is associative. -/
theorem cupProduct_assoc :
    (cupProduct f p q h sq ▷
        (modulePushforwardDerived.{u, u, u, u, u, u}
          (RingedSpace.DeRham.baseChangeHom
            (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p)) ≫
        cupProduct f p q h sq =
      (α_
          ((modulePushforwardDerived.{u, u, u, u, u, u}
            (RingedSpace.DeRham.baseChangeHom
              (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p))
          ((modulePushforwardDerived.{u, u, u, u, u, u}
            (RingedSpace.DeRham.baseChangeHom
              (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p))
          ((modulePushforwardDerived.{u, u, u, u, u, u}
            (RingedSpace.DeRham.baseChangeHom
              (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p))).hom ≫
        ((modulePushforwardDerived.{u, u, u, u, u, u}
            (RingedSpace.DeRham.baseChangeHom
              (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p) ◁
          cupProduct f p q h sq) ≫
        cupProduct f p q h sq := sorry

/-- Derived global sections on `Y` of the relative de Rham direct image. -/
noncomputable abbrev pushedGlobalDerivedObject :=
  (moduleDerivedGlobalSections.{u}
    (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).obj
      ((modulePushforwardDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p))

/-- The multiplication on derived global sections induced by the relative cup product. -/
noncomputable def pushedGlobalMultiplication
    [MonoidalCategory (coefficientDerived q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal] :
    pushedGlobalDerivedObject f p q h sq ⊗
      pushedGlobalDerivedObject f p q h sq ⟶
      pushedGlobalDerivedObject f p q h sq :=
  Functor.LaxMonoidal.μ
      (moduleDerivedGlobalSections.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))
      ((modulePushforwardDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p))
      ((modulePushforwardDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p)) ≫
    (moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).map
        (cupProduct f p q h sq)

/-- The pushed global multiplication is the global-sections tensorator followed by the image
of `cupProduct`. -/
theorem pushedGlobalMultiplication_eq
    [MonoidalCategory (coefficientDerived q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal] :
    pushedGlobalMultiplication f p q h sq =
      Functor.LaxMonoidal.μ
          (moduleDerivedGlobalSections.{u}
            (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))
          ((modulePushforwardDerived.{u, u, u, u, u, u}
            (RingedSpace.DeRham.baseChangeHom
              (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p))
          ((modulePushforwardDerived.{u, u, u, u, u, u}
            (RingedSpace.DeRham.baseChangeHom
              (coefficientSheafedSquare f p q h sq))).obj (derivedComplex p)) ≫
        (moduleDerivedGlobalSections.{u}
          (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).map
            (cupProduct f p q h sq) := sorry

/-- Cohomology of derived global sections of the relative de Rham direct image. -/
noncomputable abbrev pushedCohomology (n : ℤ) :=
  (DerivedCategory.homologyFunctor (coefficientModules q) n).obj
    (pushedGlobalDerivedObject f p q h sq)

/-- The homotopy-level source of the derived global-sections comparison for the given square. -/
noncomputable abbrev pushedComparisonSource
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    :
    ModuleHomotopy.{u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ⥤
      ModuleSections.Derived.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom) :=
  moduleGlobalSectionsToModuleDerived.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ⋙
    globalSectionsRestrictionDerived.{u, u, u, u, u, u}
      (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))

/-- The homotopy-level target of the derived global-sections comparison for the given square. -/
noncomputable abbrev pushedComparisonTarget
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    :
    ModuleHomotopy.{u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ⥤
      ModuleSections.Derived.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom) :=
  (modulePushforward.{u} (RingedSpace.DeRham.baseChangeHom
      (coefficientSheafedSquare f p q h sq))).mapHomotopyCategory (up ℤ) ⋙
    moduleGlobalSectionsToModuleDerived.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)

/-- The derived source of the global-sections comparison for the given square. -/
noncomputable abbrev pushedComparisonSourceDerived :
    ModuleDerived.{u, u, u, u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ⥤
      ModuleSections.Derived.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom) :=
  moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ⋙
    globalSectionsRestrictionDerived.{u, u, u, u, u, u}
      (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))

/-- The derived target of the global-sections comparison for the given square. -/
noncomputable abbrev pushedComparisonTargetDerived :
    ModuleDerived.{u, u, u, u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ⥤
      ModuleSections.Derived.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom) :=
  modulePushforwardDerived.{u, u, u, u, u, u}
      (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq)) ⋙
    moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)

/-- The canonical right-derived unit for the source comparison functor. -/
noncomputable def pushedComparisonSourceUnit
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    :
    pushedComparisonSource f p q h sq ⟶
      moduleLocalization.{u}
          (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ⋙
        pushedComparisonSourceDerived f p q h sq :=
  Functor.whiskerRight
      (Functor.totalRightDerivedUnit
        (moduleGlobalSectionsToModuleDerived.{u}
          (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
        (moduleLocalization.{u}
          (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
        (ModuleQis.{u}
          (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)))
      (globalSectionsRestrictionDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))) ≫
    (Functor.associator
      (moduleLocalization.{u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
      (moduleDerivedGlobalSections.{u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
      (globalSectionsRestrictionDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq)))).hom

/-- The canonical right-derived unit for the target comparison functor. -/
noncomputable def pushedComparisonTargetUnit
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    :
    pushedComparisonTarget f p q h sq ⟶
      moduleLocalization.{u}
          (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ⋙
        pushedComparisonTargetDerived f p q h sq :=
  Functor.whiskerLeft
      ((modulePushforward.{u} (RingedSpace.DeRham.baseChangeHom
        (coefficientSheafedSquare f p q h sq))).mapHomotopyCategory (up ℤ))
      (Functor.totalRightDerivedUnit
        (moduleGlobalSectionsToModuleDerived.{u}
          (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))
        (moduleLocalization.{u}
          (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))
        (ModuleQis.{u}
          (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))) ≫
    (Functor.associator
      ((modulePushforward.{u} (RingedSpace.DeRham.baseChangeHom
        (coefficientSheafedSquare f p q h sq))).mapHomotopyCategory (up ℤ))
      (moduleLocalization.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))
      (moduleDerivedGlobalSections.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))).hom ≫
    Functor.whiskerRight
      (Functor.totalRightDerivedUnit
        (modulePushforwardToDerived.{u, u, u, u, u, u}
          (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq)))
        (moduleLocalization.{u}
          (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
        (ModuleQis.{u}
          (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)))
      (moduleDerivedGlobalSections.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)) ≫
    (Functor.associator
      (moduleLocalization.{u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
      (modulePushforwardDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq)))
      (moduleDerivedGlobalSections.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))).hom

/-- The homotopy-level natural isomorphism underlying the comparison for the given square. -/
noncomputable def pushedComparisonHomotopyIso
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    :
    pushedComparisonSource f p q h sq ≅ pushedComparisonTarget f p q h sq :=
  (Functor.associator
      ((moduleGlobalSectionsFunctor.{u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).mapHomotopyCategory (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory (_root_.ModuleCat.{u} (coefficientRing p)) (up ℤ) ⥤
          ModuleSections.Derived.{u}
            (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
      (globalSectionsRestrictionDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq)))) ≪≫
    Functor.isoWhiskerLeft
      ((moduleGlobalSectionsFunctor.{u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).mapHomotopyCategory (up ℤ))
      ((globalSectionsRestriction.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).mapDerivedCategoryFactorsh) ≪≫
    (Functor.associator
      ((moduleGlobalSectionsFunctor.{u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).mapHomotopyCategory (up ℤ))
      ((globalSectionsRestriction.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).mapHomotopyCategory (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory (_root_.ModuleCat.{u} (coefficientRing q)) (up ℤ) ⥤
          ModuleSections.Derived.{u}
            (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso
        (Iso.refl
          (moduleGlobalSectionsFunctor.{u}
              (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ⋙
            globalSectionsRestriction.{u, u, u, u, u, u}
              (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))))
        (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory (_root_.ModuleCat.{u} (coefficientRing q)) (up ℤ) ⥤
          ModuleSections.Derived.{u}
            (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)) ≪≫
    Functor.isoWhiskerRight
      (NatIso.mapHomotopyCategory
        (moduleGlobalSectionsPushforwardNatIso.{u}
          (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))) (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory (_root_.ModuleCat.{u} (coefficientRing q)) (up ℤ) ⥤
          ModuleSections.Derived.{u}
            (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)) ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso
        (Iso.refl
          ((modulePushforward.{u} (RingedSpace.DeRham.baseChangeHom
              (coefficientSheafedSquare f p q h sq))) ⋙
            moduleGlobalSectionsFunctor.{u}
              (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)))
        (up ℤ)).symm
      (DerivedCategory.Qh :
        HomotopyCategory (_root_.ModuleCat.{u} (coefficientRing q)) (up ℤ) ⥤
          ModuleSections.Derived.{u}
            (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)) ≪≫
    (Functor.associator
      ((modulePushforward.{u} (RingedSpace.DeRham.baseChangeHom
        (coefficientSheafedSquare f p q h sq))).mapHomotopyCategory (up ℤ))
      ((moduleGlobalSectionsFunctor.{u}
        (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).mapHomotopyCategory (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory (_root_.ModuleCat.{u} (coefficientRing q)) (up ℤ) ⥤
          ModuleSections.Derived.{u}
            (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)))

/-- The specialized source is a right-derived model of restricted global sections. -/
noncomputable instance pushedComparisonSource_isRightDerived
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    :
    (pushedComparisonSourceDerived f p q h sq).IsRightDerivedFunctor
      (pushedComparisonSourceUnit f p q h sq)
      (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)) := by
  exact ModuleSections.derivedGlobalSectionsSource_isRightDerived
    (f := RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))

/-- The specialized target is a right-derived model of global sections after direct image. -/
noncomputable instance pushedComparisonTarget_isRightDerived
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    :
    (pushedComparisonTargetDerived f p q h sq).IsRightDerivedFunctor
      (pushedComparisonTargetUnit f p q h sq)
      (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)) := by
  exact ModuleSections.derivedGlobalSectionsTarget_isRightDerived
    (f := RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))

/-- The canonical derived global-sections/direct-image comparison specialized to the square. -/
noncomputable def pushedDerivedGlobalSectionsIso
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    :
    pushedComparisonSourceDerived f p q h sq ≅
      pushedComparisonTargetDerived f p q h sq :=
  Functor.rightDerivedNatIso
    (pushedComparisonSourceDerived f p q h sq)
    (pushedComparisonTargetDerived f p q h sq)
    (pushedComparisonSourceUnit f p q h sq)
    (pushedComparisonTargetUnit f p q h sq)
    (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
    (pushedComparisonHomotopyIso f p q h sq)

/-- The derived global-sections comparison is the right-derived transport of the canonical
homotopy-level comparison. -/
theorem pushedDerivedGlobalSectionsIso_eq
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    :
    pushedDerivedGlobalSectionsIso f p q h sq =
      Functor.rightDerivedNatIso
        (pushedComparisonSourceDerived f p q h sq)
        (pushedComparisonTargetDerived f p q h sq)
        (pushedComparisonSourceUnit f p q h sq)
        (pushedComparisonTargetUnit f p q h sq)
        (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
        (pushedComparisonHomotopyIso f p q h sq) := sorry

/-- The canonical global-sections and exact restriction comparison between pushed cohomology
and relative de Rham cohomology with scalars restricted to `q⁻¹ᴼᵏ_T`. -/
noncomputable def pushedCohomologyIso
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    (n : ℤ) :
    pushedCohomology f p q h sq n ≅
      (globalSectionsRestriction.{u}
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).obj (cohomology p n) :=
  (DerivedCategory.homologyFunctor (coefficientModules q) n).mapIso
      ((pushedDerivedGlobalSectionsIso f p q h sq).app (derivedComplex p)).symm ≪≫
    ModuleCat.RestrictScalars.homologyIso
      (globalSectionsMap
        (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).hom (globalDerivedObject p) n

/-- The pushed cohomology comparison is induced by the derived global-sections comparison and
exact restriction of scalars. -/
theorem pushedCohomologyIso_eq
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    (n : ℤ) :
    pushedCohomologyIso f p q h sq n =
      (DerivedCategory.homologyFunctor (coefficientModules q) n).mapIso
          ((pushedDerivedGlobalSectionsIso f p q h sq).app (derivedComplex p)).symm ≪≫
        ModuleCat.RestrictScalars.homologyIso
          (globalSectionsMap
            (RingedSpace.DeRham.baseChangeHom
              (coefficientSheafedSquare f p q h sq))).hom (globalDerivedObject p) n := sorry

/-- The supplied sheaf-localization tensorator on actual cochain complexes, including
Mathlib's specified comparison between `quotient ⋙ Qh` and `Q`. -/
noncomputable def coefficientLocalizationTensorator
    (K L : CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ) :
    DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj L ⟶
      DerivedCategory.Q.obj (K ⊗ L) :=
  let e := DerivedCategory.quotientCompQhIso
    (RingedSpace.DeRham.Modules p.toLRSHom.toShHom)
  (e.inv.app K ⊗ₘ e.inv.app L) ≫
    Functor.LaxMonoidal.μ
      (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
      ((HomotopyCategory.quotient _ (up ℤ)).obj K)
      ((HomotopyCategory.quotient _ (up ℤ)).obj L) ≫
    (moduleLocalization.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).map
      (Functor.LaxMonoidal.μ (HomotopyCategory.quotient _ (up ℤ)) K L) ≫
    e.hom.app (K ⊗ L)

/-- The binary pairing on pushed sections before a multiplication or cohomological degree is
chosen. This exposes all three supplied tensor maps: sections, direct image, and localization. -/
noncomputable def pushedCoefficientPairing
    [MonoidalCategory (coefficientDerived q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal]
    (T : CoefficientTensorModel q)
    (K L : CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ) :
    (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj K)
        ⊗[coefficientRing q]^L
      (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj L) ⟶
    (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj (K ⊗ L)) :=
  let F := modulePushforwardDerived.{u}
    (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))
  let G := moduleDerivedGlobalSections.{u}
    (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)
  (T.objIsoTensor (G.obj (F.obj (DerivedCategory.Q.obj K)))
      (G.obj (F.obj (DerivedCategory.Q.obj L)))).hom ≫
    Functor.LaxMonoidal.μ G (F.obj (DerivedCategory.Q.obj K))
      (F.obj (DerivedCategory.Q.obj L)) ≫
    G.map
      (RingedSite.Hom.modulePushforwardDerived.genericCupProduct
          (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))
          (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≫
        F.map (coefficientLocalizationTensorator p K L))

-- Concrete coefficient rings expose overlapping section-ring tensor instances; scope the
-- extra search budget to this declaration.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1200000 in
/-- Structural normalization for the conditional pushed-sections API. For every pair of
coefficient complexes, the specified sections/direct-image comparison must intertwine the
supplied binary tensorator with the canonical coefficient pairing and the adjoint restriction
tensorator. There is no wedge, de Rham complex, or cohomological degree in this condition.
In particular it is not invariant under changing the sign of a free sections tensorator. -/
def IsCanonicalPushedCoefficientPairing
    [MonoidalCategory (coefficientDerived q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    (T : CoefficientTensorModel q) : Prop :=
  ∀ K L : CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ,
    let F : coefficientDerived p ⥤ coefficientDerived q :=
      globalSectionsRestrictionDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))
    let θ := pushedDerivedGlobalSectionsIso f p q h sq
    let A : coefficientDerived p := (globalDerivedFunctor p).obj K
    let B : coefficientDerived p := (globalDerivedFunctor p).obj L
    let θK : F.obj A ≅
        (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj K) :=
      θ.app (DerivedCategory.Q.obj K)
    let θL : F.obj B ≅
        (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj L) :=
      θ.app (DerivedCategory.Q.obj L)
    pushedCoefficientPairing f p q h sq T K L ≫
        θ.inv.app (DerivedCategory.Q.obj (K ⊗ L)) =
      (T.objIsoTensor
          ((pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj K))
          ((pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj L))).hom ≫
        (θK.inv ⊗ₘ θL.inv) ≫
        (T.objIsoTensor (F.obj A) (F.obj B)).inv ≫
        restrictionDerivedTensorator (R := coefficientRing q) (S := coefficientRing p)
          (globalSectionsMap
            (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))).hom A B ≫
        F.map (canonicalCoefficientPairing p K L)

-- Concrete coefficient rings expose overlapping section-ring tensor instances; scope the
-- extra search budget to this declaration.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1200000 in
/-- The degreewise cohomology product induced by the relative cup product after derived global
sections on `Y`, relative to an explicit coefficient tensor model. No strong monoidal
localization on coefficient modules is required. -/
noncomputable def pushedCohomologyCupProduct
    [MonoidalCategory (coefficientDerived q)]
    [∀ G₁ G₂ : GradedObject ℤ (coefficientModules q), GradedObject.HasTensor G₁ G₂]
    [∀ G₁ G₂ G₃ : GradedObject ℤ (coefficientModules q),
      GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
    [∀ G₁ G₂ G₃ : GradedObject ℤ (coefficientModules q),
      GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
    [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (coefficientModules q),
      GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
    [HomotopyCategory.Koszul.TensorDescends (C := coefficientModules q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal]
    (T : CoefficientTensorModel q) (i j : ℤ) :
    CategoryTheory.MonoidalCategory.tensorObj (C := coefficientModules q)
        ((DerivedCategory.homologyFunctor (coefficientModules q) i).obj
          (pushedGlobalDerivedObject f p q h sq))
        ((DerivedCategory.homologyFunctor (coefficientModules q) j).obj
          (pushedGlobalDerivedObject f p q h sq)) ⟶
      (DerivedCategory.homologyFunctor (coefficientModules q) (i + j)).obj
        (pushedGlobalDerivedObject f p q h sq) :=
  CategoryTheory.derivedCohomologyProductWith
      (hD := ModuleCat.hasDerivedCategory (coefficientRing q))
      T i j
      (pushedGlobalDerivedObject f p q h sq)
      (pushedGlobalDerivedObject f p q h sq) ≫
    (DerivedCategory.homologyFunctor (coefficientModules q) (i + j)).map
      ((T.objIsoTensor
          (pushedGlobalDerivedObject f p q h sq)
          (pushedGlobalDerivedObject f p q h sq)).hom ≫
        pushedGlobalMultiplication f p q h sq)

-- Concrete coefficient rings expose overlapping section-ring tensor instances; scope the
-- extra search budget to this declaration.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1200000 in
/-- The pushed cohomology product is obtained from the canonical derived tensor comparison and
the multiplication induced by `cupProduct`. -/
theorem pushedCohomologyCupProduct_eq
    [MonoidalCategory (coefficientDerived q)]
    [∀ G₁ G₂ : GradedObject ℤ (coefficientModules q), GradedObject.HasTensor G₁ G₂]
    [∀ G₁ G₂ G₃ : GradedObject ℤ (coefficientModules q),
      GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
    [∀ G₁ G₂ G₃ : GradedObject ℤ (coefficientModules q),
      GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
    [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (coefficientModules q),
      GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
    [HomotopyCategory.Koszul.TensorDescends (C := coefficientModules q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal]
    (T : CoefficientTensorModel q) (i j : ℤ) :
    pushedCohomologyCupProduct f p q h sq T i j =
      CategoryTheory.derivedCohomologyProductWith
          (hD := ModuleCat.hasDerivedCategory (coefficientRing q))
          T i j
          (pushedGlobalDerivedObject f p q h sq)
          (pushedGlobalDerivedObject f p q h sq) ≫
        (DerivedCategory.homologyFunctor (coefficientModules q) (i + j)).map
          ((T.objIsoTensor
              (pushedGlobalDerivedObject f p q h sq)
              (pushedGlobalDerivedObject f p q h sq)).hom ≫
            pushedGlobalMultiplication f p q h sq) := rfl

-- Concrete coefficient rings expose overlapping section-ring tensor instances; scope the
-- extra search budget to this declaration.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1200000 in
/-- Under structural normalization of the binary pairing on all coefficient complexes,
the product induced by `cupProduct` reproduces the canonical de Rham cup product.
The normalization is essential: an arbitrary lax sections tensorator can be sign-twisted. -/
theorem pushedCohomologyCupProduct_compatibility
    [MonoidalCategory (coefficientDerived q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    (T : CoefficientTensorModel q)
    (hcanonical : IsCanonicalPushedCoefficientPairing f p q h sq T)
    (i j : ℤ) :
    pushedCohomologyCupProduct f p q h sq T i j ≫
        (pushedCohomologyIso f p q h sq (i + j)).hom =
      (CategoryTheory.MonoidalCategory.tensorHom
          (pushedCohomologyIso f p q h sq i).hom
          (pushedCohomologyIso f p q h sq j).hom) ≫
        globalSectionsRestrictionTensorator f p q h sq
          (cohomology p i) (cohomology p j) ≫
        (globalSectionsRestriction.{u}
          (RingedSpace.DeRham.baseChangeHom
            (coefficientSheafedSquare f p q h sq))).map
          (cohomologyCupProduct p i j) := sorry

section WitnessPushed

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

/-- Transport of the native coefficient pairing using precisely the witness's restriction mate.
It retains the existing tensor coordinates and fixed sections/direct-image isomorphism. -/
noncomputable def pushedCoefficientPairingOf
    [MonoidalCategory (coefficientDerived q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u}
        (globalSectionsMap (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).hom)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (coefficientModules q) (up ℤ)))
    (T : CoefficientTensorModel q)
    (K L : CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ) :
    (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj K)
        ⊗[coefficientRing q]^L
      (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj L) ⟶
    (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj (K ⊗ L)) :=
    let F : coefficientDerived p ⥤ coefficientDerived q :=
      globalSectionsRestrictionDerived.{u, u, u, u, u, u}
        (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))
    let θ := pushedDerivedGlobalSectionsIso f p q h sq
    let A : coefficientDerived p := (globalDerivedFunctor p).obj K
    let B : coefficientDerived p := (globalDerivedFunctor p).obj L
    let θK : F.obj A ≅
        (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj K) :=
      θ.app (DerivedCategory.Q.obj K)
    let θL : F.obj B ≅
        (pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj L) :=
      θ.app (DerivedCategory.Q.obj L)
    ((T.objIsoTensor
          ((pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj K))
          ((pushedComparisonTargetDerived f p q h sq).obj (DerivedCategory.Q.obj L))).hom ≫
        (θK.inv ⊗ₘ θL.inv) ≫
        (T.objIsoTensor (F.obj A) (F.obj B)).inv ≫
        restrictionDerivedTensoratorOf (R := coefficientRing q) (S := coefficientRing p)
          (globalSectionsMap
            (RingedSpace.DeRham.baseChangeHom (coefficientSheafedSquare f p q h sq))).hom w A B ≫
        F.map (canonicalCoefficientPairing p K L)) ≫
        θ.hom.app (DerivedCategory.Q.obj (K ⊗ L))

/-- Structural normalization identifies the witness transport with the existing pushed pairing. -/
theorem pushedCoefficientPairingOf_eq
    [MonoidalCategory (coefficientDerived q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u}
        (globalSectionsMap (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).hom)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (coefficientModules q) (up ℤ)))
    (T : CoefficientTensorModel q)
    (hcanonical : IsCanonicalPushedCoefficientPairing f p q h sq T)
    (K L : CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ) :
    pushedCoefficientPairingOf f p q h sq w T K L =
      pushedCoefficientPairing f p q h sq T K L := by
  unfold pushedCoefficientPairingOf
  dsimp only
  rw [restrictionDerivedTensoratorOf_eq]
  have hpair := congrArg
    (fun k => k ≫ (pushedDerivedGlobalSectionsIso f p q h sq).hom.app
      (DerivedCategory.Q.obj (K ⊗ L))) (hcanonical K L)
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using hpair.symm

/-- The degreewise product obtained from the witness pairing and wedge multiplication. -/
noncomputable def pushedCohomologyCupProductOf
    [MonoidalCategory (coefficientDerived q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u}
        (globalSectionsMap (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).hom)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (coefficientModules q) (up ℤ)))
    (T : CoefficientTensorModel q) (i j : ℤ) :=
  CategoryTheory.derivedCohomologyProductWith
      (hD := ModuleCat.hasDerivedCategory (coefficientRing q))
      T i j (pushedGlobalDerivedObject f p q h sq)
        (pushedGlobalDerivedObject f p q h sq) ≫
    (DerivedCategory.homologyFunctor (coefficientModules q) (i + j)).map
      (pushedCoefficientPairingOf f p q h sq w T (extendedDeRhamComplex p) (extendedDeRhamComplex p) ≫
        (pushedComparisonTargetDerived f p q h sq).map (DerivedCategory.Q.map (extendedWedge p)))

/-- With structural normalization, the witness product factors through the original
pushed coefficient pairing followed by wedge; the witness is used in its construction. -/
theorem pushedCohomologyCupProductOf_factor
    [MonoidalCategory (coefficientDerived q)]
    [(moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).LaxMonoidal]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).Additive]
    [(moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).Additive]
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u}
        (globalSectionsMap (RingedSpace.DeRham.baseChangeHom
          (coefficientSheafedSquare f p q h sq))).hom)).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (coefficientModules q) (up ℤ)))
    (T : CoefficientTensorModel q)
    (hcanonical : IsCanonicalPushedCoefficientPairing f p q h sq T)
    (i j : ℤ) :
    pushedCohomologyCupProductOf f p q h sq w T i j =
  CategoryTheory.derivedCohomologyProductWith
      (hD := ModuleCat.hasDerivedCategory (coefficientRing q))
      T i j (pushedGlobalDerivedObject f p q h sq)
        (pushedGlobalDerivedObject f p q h sq) ≫
    (DerivedCategory.homologyFunctor (coefficientModules q) (i + j)).map
      (pushedCoefficientPairing f p q h sq T (extendedDeRhamComplex p) (extendedDeRhamComplex p) ≫
        (pushedComparisonTargetDerived f p q h sq).map (DerivedCategory.Q.map (extendedWedge p))) := by
  unfold pushedCohomologyCupProductOf
  rw [pushedCoefficientPairingOf_eq f p q h sq w T hcanonical]


end WitnessPushed

end AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
