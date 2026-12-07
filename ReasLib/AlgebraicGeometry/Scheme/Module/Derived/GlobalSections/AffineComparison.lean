module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologicalDimension
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# The nonnegative affine global-sections comparison

The comparison in this file is made from the ordinary section functor.  Its degree-zero map is
the kernel comparison followed by the actual homology quotient, so no inverse of a derived
equivalence is used to define it.  The derived comparison uses the specified K-injective model and actual scalar restriction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-! The ordinary affine section functor, with its specified `A`-module structure. -/
noncomputable abbrev affineComparisonSectionsFunctor (A : CommRingCat.{u}) :
    (Spec A).toRingedSpace.Modules ⥤ ModuleCat A :=
  AlgebraicGeometry.RingedSpace.moduleGlobalSectionsFunctor (Spec A).toRingedSpace ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom

/-! Positive cohomology vanishes for every quasi-coherent module on an affine scheme. -/
theorem affineQcoh_higherCohomology_isZero (A : CommRingCat.{u})
    (M : (Spec A).Modules) [M.IsQuasicoherent] (p : ℕ) (hp : 0 < p) :
    IsZero (((SheafOfModules.toSheaf (Spec A).ringCatSheaf).obj M).H' p ⊤) := by
  letI : IsAffine (Spec A) := inferInstance
  exact Scheme.higherCohomology_isZero_of_isAffine M p hp

/-! The canonical comparison on degree-zero homology of a nonnegative affine complex. -/
noncomputable def affineNonnegativeHomologyZeroComparison (A : CommRingCat.{u})
    (K : CochainComplex (Spec A).toRingedSpace.Modules ℕ) :
    (((affineComparisonSectionsFunctor A).mapHomologicalComplex (up ℕ)).obj K).homology 0 ≅
      (affineComparisonSectionsFunctor A).obj (K.homology 0) :=
  Functor.Derived.CohomologyComparison.homologyZeroComparisonIso
    (affineComparisonSectionsFunctor A) K

@[simp]
theorem affineNonnegativeHomologyZeroComparison_hom (A : CommRingCat.{u})
    (K : CochainComplex (Spec A).toRingedSpace.Modules ℕ) :
    (affineNonnegativeHomologyZeroComparison A K).hom =
      Functor.Derived.CohomologyComparison.homologyComparison
        (affineComparisonSectionsFunctor A) (K.sc 0) :=
  Functor.Derived.CohomologyComparison.homologyZeroComparisonIso_hom
    (affineComparisonSectionsFunctor A) K

@[reassoc]
theorem affineNonnegativeHomologyZeroComparison_naturality (A : CommRingCat.{u})
    {K L : CochainComplex (Spec A).toRingedSpace.Modules ℕ} (f : K ⟶ L) :
    HomologicalComplex.homologyMap
        (((affineComparisonSectionsFunctor A).mapHomologicalComplex (up ℕ)).map f) 0 ≫
        (affineNonnegativeHomologyZeroComparison A L).hom =
      (affineNonnegativeHomologyZeroComparison A K).hom ≫
        (affineComparisonSectionsFunctor A).map (HomologicalComplex.homologyMap f 0) := by
  rw [affineNonnegativeHomologyZeroComparison_hom,
    affineNonnegativeHomologyZeroComparison_hom]
  exact Functor.Derived.CohomologyComparison.homologyComparison_naturality
    (affineComparisonSectionsFunctor A)
    ((HomologicalComplex.shortComplexFunctor (Spec A).toRingedSpace.Modules (up ℕ) 0).map f)

@[reassoc (attr := simp)]
theorem affineNonnegativeHomologyZeroComparison_homologyπ (A : CommRingCat.{u})
    (K : CochainComplex (Spec A).toRingedSpace.Modules ℕ) :
    (((affineComparisonSectionsFunctor A).mapHomologicalComplex (up ℕ)).obj K).homologyπ 0 ≫
        (affineNonnegativeHomologyZeroComparison A K).hom =
      Functor.Derived.CohomologyComparison.cyclesComparison
        (affineComparisonSectionsFunctor A) (K.sc 0) ≫
        (affineComparisonSectionsFunctor A).map (K.homologyπ 0) := by
  let F := affineComparisonSectionsFunctor A
  change ((K.sc 0).map F).homologyπ ≫
      (affineNonnegativeHomologyZeroComparison A K).hom = _
  rw [affineNonnegativeHomologyZeroComparison_hom]
  exact Functor.Derived.CohomologyComparison.homologyπ_homologyComparison F (K.sc 0)

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.DerivedQCoh.AffineComparison

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The affine degree-zero comparison for an actual derived quasicoherent
object.  Its source is the homology of the specified `affineGlobalSections`
coefficient model, and its target is the original `moduleSpecΓFunctor`
coefficient model. -/
noncomputable def affineHomologyZeroComparison (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    (DerivedCategory.homologyFunctor (ModuleCat A) 0).obj
        ((AlgebraicGeometry.Scheme.DerivedQCoh.affineGlobalSections A).obj E) ⟶
      ((AlgebraicGeometry.moduleSpecΓFunctor (R := A)).obj
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).obj E.obj)) := by
  let L := (AlgebraicGeometry.Scheme.DerivedQCoh.globalSections (Spec A)).obj E
  let e := ModuleCat.derivedRestrictionHomologyIso (Scheme.ΓSpecIso A).inv.hom L 0
  let c := (AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.derivedHomologyZeroComparison
    (Spec A).toRingedSpace).app E.obj
  exact e.hom ≫ (ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom).map c

@[simp]
theorem affineHomologyZeroComparison_eq (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    affineHomologyZeroComparison A E =
      (ModuleCat.derivedRestrictionHomologyIso (Scheme.ΓSpecIso A).inv.hom
        ((AlgebraicGeometry.Scheme.DerivedQCoh.globalSections (Spec A)).obj E) 0).hom ≫
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom).map
          ((AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.derivedHomologyZeroComparison
            (Spec A).toRingedSpace).app E.obj) := rfl

/-- The specified objectwise scalar-restriction comparison is the component of
its exact-functor natural comparison. -/
theorem affineRestrictionHomologyIso_eq (A : CommRingCat.{u})
    (L : DerivedCategory (ModuleCat (Scheme.globalSectionsRing (Spec A)))) :
    ModuleCat.derivedRestrictionHomologyIso (Scheme.ΓSpecIso A).inv.hom L 0 =
      (Functor.MapDerivedCategory.homologyFunctorIso
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom) 0).app L := by
  let R := ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom
  let e := DerivedCategory.Q.objObjPreimageIso L
  let η := Functor.MapDerivedCategory.homologyFunctorIso R 0
  apply Iso.ext
  apply (cancel_epi ((R.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor _ 0).map e.hom)).1
  change _ ≫ _ = _ ≫ η.hom.app L
  erw [η.hom.naturality e.hom]
  have hQ := Localization.liftNatTrans_app
    (DerivedCategory.Q : CochainComplex _ ℤ ⥤ _)
    (HomologicalComplex.quasiIso _ (.up ℤ)) _ _
    (R.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor _ 0)
    (DerivedCategory.homologyFunctor _ 0 ⋙ R)
    (HomologicalComplex.mapHomologyFunctorIso R 0).hom (DerivedCategory.Q.objPreimage L)
  change η.hom.app (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage L)) = _ at hQ
  rw [hQ]
  simp [ModuleCat.derivedRestrictionHomologyIso, e, η, R,
    Localization.Lifting.iso,
    Functor.MapDerivedCategory.homologySourceLifting,
    Functor.MapDerivedCategory.homologyTargetLifting,
    Functor.MapDerivedCategory.homologySourceFactors,
    Functor.MapDerivedCategory.homologyTargetFactors,
    HomologicalComplex.mapHomologyFunctorIso,
    HomologicalComplex.mapHomologyIso,
    ← Functor.map_comp_assoc, ← Functor.map_comp]

@[reassoc]
theorem affineHomologyZeroComparison_naturality (A : CommRingCat.{u})
    {E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)} (f : E ⟶ F) :
    (DerivedCategory.homologyFunctor (ModuleCat A) 0).map
          ((AlgebraicGeometry.Scheme.DerivedQCoh.affineGlobalSections A).map f) ≫
        affineHomologyZeroComparison A F =
      affineHomologyZeroComparison A E ≫
        (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).map
          ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).map f.hom) := by
  simp only [affineHomologyZeroComparison_eq, affineRestrictionHomologyIso_eq]
  let R := ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom
  let η := Functor.MapDerivedCategory.homologyFunctorIso R 0
  have hn := η.hom.naturality ((globalSections (Spec A)).map f)
  have hc := AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.derivedHomologyZeroComparison_naturality
    (Spec A).toRingedSpace f.hom
  change _ ≫ (η.app _).hom ≫ R.map _ = ((η.app _).hom ≫ R.map _) ≫ _
  erw [← Category.assoc, hn, Category.assoc, ← R.map_comp, hc, R.map_comp] <;> rfl

/- The invertibility statement is a named proposition.  The map itself above
is canonical and contains all coefficient-model data; this proposition is the
place where the bounded-below and affine vanishing proof is discharged. -/
theorem affineHomologyZeroComparison_isIso
    (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace))
    [E.obj.IsGE 0] : IsIso (affineHomologyZeroComparison A E) := by
  let L := (AlgebraicGeometry.Scheme.DerivedQCoh.globalSections (Spec A)).obj E
  let e := ModuleCat.derivedRestrictionHomologyIso (Scheme.ΓSpecIso A).inv.hom L 0
  let c := (AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.derivedHomologyZeroComparison
    (Spec A).toRingedSpace).app E.obj
  have hc : IsIso c :=
    AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.derivedHomologyZeroComparison_isIso_of_isGE
      (Spec A).toRingedSpace E.obj
  have hmap : IsIso ((ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom).map c) :=
    @Functor.map_isIso _ _ _ _ _ _
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom) c hc
  have hcomp : IsIso
      (e.hom ≫ (ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom).map c) :=
    IsIso.comp_isIso' e.isIso_hom hmap
  rw [affineHomologyZeroComparison_eq]
  exact hcomp


end AlgebraicGeometry.Scheme.DerivedQCoh.AffineComparison


namespace AlgebraicGeometry.Scheme.DerivedQCoh

theorem affineQcoh_positive_cohomology_isZero (A : CommRingCat.{u})
    (ℱ : (Spec A).Modules) [ℱ.IsQuasicoherent] (p : ℕ) (hp : 0 < p) :
    IsZero (((SheafOfModules.toSheaf (Spec A).ringCatSheaf).obj ℱ).H' p ⊤) := by
  exact Scheme.higherCohomology_isZero_of_isAffine ℱ p hp

/-- Uniform ordinary positive-degree vanishing on affine quasi-coherent modules. -/
theorem affineQcoh_cohomologicalDimension_zero (A : CommRingCat.{u}) :
    ∀ (p : ℕ), 0 < p → ∀ (ℱ : (Spec A).Modules),
      ℱ.IsQuasicoherent →
        IsZero (((SheafOfModules.toSheaf (Spec A).ringCatSheaf).obj ℱ).H' p ⊤) := by
  intro p hp ℱ hℱ
  letI := hℱ
  exact affineQcoh_positive_cohomology_isZero A ℱ p hp

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open DerivedCategory.TStructure
open Functor.RightDerived

set_option backward.isDefEq.respectTransparency false

/-- The affine bound is zero, i.e. the truncation parameter is `N = 1`. -/
theorem affineSectionsAsAbelian_cohomologicalDimension_zero (A : CommRingCat.{u}) :
    Functor.HasCohomologicalDimensionLEOn
      (RingedSpace.moduleSectionsAsAbelianFunctor (Spec A).toRingedSpace ⊤)
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace) 0 := by
  intro p hp M hM
  letI : M.IsQuasicoherent := hM
  let V := forget₂ (ModuleCat (RingedSpace.sectionsRingOnOpen (Spec A).toRingedSpace ⊤))
    AddCommGrpCat.{u}
  let e := (Functor.RightDerived.postcompIso
    (RingedSpace.moduleSectionsEvaluationFunctor (Spec A).toRingedSpace ⊤) V p).app M ≪≫
      (RingedSpace.moduleCohomologyAtOpenForgetIso (X := (Spec A).toRingedSpace) ⊤ p).app M
  exact (affineQcoh_higherCohomology_isZero A M p (by omega)).of_iso e

theorem affineSectionsAsAbelian_lowerTruncation_homologyMap_isIso (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
      ((KInjective.functor
        (RingedSpace.moduleSectionsAsAbelianFunctor (Spec A).toRingedSpace ⊤)).map
        ((t.truncGEπ 0).app E.obj))) := by
  simpa using lowerTruncation_homologyMap_isIso
    (RingedSpace.moduleSectionsAsAbelianFunctor (Spec A).toRingedSpace ⊤)
    1 (affineSectionsAsAbelian_cohomologicalDimension_zero A) E 0 0 le_rfl

/-- The actual lower truncation, retaining quasicoherent cohomology. -/
def affineTruncGEZero (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace) := by
  refine ⟨(t.truncGE 0).obj E.obj, ?_⟩
  intro j
  by_cases hj : j < 0
  · letI : (Scheme.Modules.fromRingedSpace (Spec A)).PreservesZeroMorphisms :=
      ⟨fun _ _ => rfl⟩
    exact (Scheme.quasiCoherentModuleProperty (Spec A)).prop_of_isZero
      ((Scheme.Modules.fromRingedSpace (Spec A)).map_isZero
        (DerivedCategory.isZero_of_isGE ((t.truncGE 0).obj E.obj) 0 j hj))
  · exact (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace).prop_of_iso
      (DerivedCategory.TruncGE.homologyIso E.obj 0 j (by omega)).symm (E.property j)

instance affineTruncGEZero_isGE (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    (affineTruncGEZero A E).obj.IsGE 0 := by
  change ((t.truncGE 0).obj E.obj).IsGE 0
  infer_instance

def affineTruncGEZeroπ (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    E ⟶ affineTruncGEZero A E := ⟨(t.truncGEπ 0).app E.obj⟩

/-- Both coefficient models evaluate the very same specified replacement complex.
Only localization's proven preimage and its comparison maps enter this definition. -/
def affineHomologyZeroForgetIso (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    (forget₂ (ModuleCat A) AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (ModuleCat A) 0).obj
        ((affineGlobalSections A).obj E)) ≅
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((KInjective.functor
        (RingedSpace.moduleSectionsAsAbelianFunctor (Spec A).toRingedSpace ⊤)).obj E.obj) := by
  let X := (Spec A).toRingedSpace
  let F := RingedSpace.moduleGlobalSectionsFunctor X
  let V := forget₂ (ModuleCat (RingedSpace.globalSectionsRing X)) AddCommGrpCat.{u}
  let G := RingedSpace.moduleSectionsAsAbelianFunctor X ⊤
  let K := DerivedCategory.Q.objPreimage E.obj
  let J := (CochainComplex.KInjectiveResolution.Construction.replacement.{u} X.Modules).obj K
  let eF : (KInjective.functor F).obj E.obj ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj J) :=
    (KInjective.functor F).mapIso (DerivedCategory.Q.objObjPreimageIso E.obj).symm ≪≫
    (Functor.RightDerived.Homotopy.kInjectiveComparisonIso F).symm.app
      (DerivedCategory.Q.obj K) ≪≫ (Functor.KInjectiveModel.fac F).app K
  let eG : (KInjective.functor G).obj E.obj ≅
      DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj J) :=
    (KInjective.functor G).mapIso (DerivedCategory.Q.objObjPreimageIso E.obj).symm ≪≫
    (Functor.RightDerived.Homotopy.kInjectiveComparisonIso G).symm.app
      (DerivedCategory.Q.obj K) ≪≫ (Functor.KInjectiveModel.fac G).app K
  let e := ModuleCat.derivedRestrictionHomologyIso (Scheme.ΓSpecIso A).inv.hom
    ((globalSections (Spec A)).obj E) 0
  exact (forget₂ (ModuleCat A) AddCommGrpCat.{u}).mapIso e ≪≫
    V.mapIso ((DerivedCategory.homologyFunctor _ 0).mapIso eF ≪≫
      (DerivedCategory.homologyFunctorFactors _ 0).app
        ((F.mapHomologicalComplex (.up ℤ)).obj J)) ≪≫
    ((((F.mapHomologicalComplex (.up ℤ)).obj J).sc 0).mapHomologyIso V).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors _ 0).app
      ((G.mapHomologicalComplex (.up ℤ)).obj J)).symm ≪≫
    ((DerivedCategory.homologyFunctor _ 0).mapIso eG).symm

/-- Coefficient-change square, including localization and restriction of scalars. -/
@[reassoc]
theorem affineHomologyZeroForgetIso_naturality (A : CommRingCat.{u})
    {E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)} (f : E ⟶ F) :
    (forget₂ (ModuleCat A) AddCommGrpCat.{u}).map
      ((DerivedCategory.homologyFunctor (ModuleCat A) 0).map
        ((affineGlobalSections A).map f)) ≫ (affineHomologyZeroForgetIso A F).hom =
    (affineHomologyZeroForgetIso A E).hom ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((KInjective.functor
          (RingedSpace.moduleSectionsAsAbelianFunctor (Spec A).toRingedSpace ⊤)).map f.hom) := by
  sorry

/-- Reflection of the abelian-valued N=1 comparison in the original module category. -/
theorem affineGlobalSections_lowerTruncation_homologyMap_isIso (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat A) 0).map
      ((affineGlobalSections A).map (affineTruncGEZeroπ A E))) := by
  let V := forget₂ (ModuleCat A) AddCommGrpCat.{u}
  let f := (DerivedCategory.homologyFunctor (ModuleCat A) 0).map
    ((affineGlobalSections A).map (affineTruncGEZeroπ A E))
  letI := affineSectionsAsAbelian_lowerTruncation_homologyMap_isIso A E
  have h : V.map f = (affineHomologyZeroForgetIso A E).hom ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((KInjective.functor
          (RingedSpace.moduleSectionsAsAbelianFunctor (Spec A).toRingedSpace ⊤)).map
          ((t.truncGEπ 0).app E.obj)) ≫
      (affineHomologyZeroForgetIso A (affineTruncGEZero A E)).inv := by
    have hn := affineHomologyZeroForgetIso_naturality A (affineTruncGEZeroπ A E)
    change V.map f ≫ (affineHomologyZeroForgetIso A (affineTruncGEZero A E)).hom =
      (affineHomologyZeroForgetIso A E).hom ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((KInjective.functor
            (RingedSpace.moduleSectionsAsAbelianFunctor (Spec A).toRingedSpace ⊤)).map
            ((t.truncGEπ 0).app E.obj)) at hn
    calc
      V.map f = (V.map f ≫
          (affineHomologyZeroForgetIso A (affineTruncGEZero A E)).hom) ≫
          (affineHomologyZeroForgetIso A (affineTruncGEZero A E)).inv := by simp
      _ = _ := by rw [hn]; simp only [Category.assoc]
  haveI : IsIso (V.map f) := by rw [h]; infer_instance
  exact isIso_of_reflects_iso f V

/-- The naturality square has its actual forward direction on both sides. -/
theorem affineHomologyZeroComparison_truncation_factorization (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    (DerivedCategory.homologyFunctor (ModuleCat A) 0).map
      ((affineGlobalSections A).map (affineTruncGEZeroπ A E)) ≫
      AffineComparison.affineHomologyZeroComparison A (affineTruncGEZero A E) =
    AffineComparison.affineHomologyZeroComparison A E ≫
      (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).map
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).map
          ((t.truncGEπ 0).app E.obj)) :=
  AffineComparison.affineHomologyZeroComparison_naturality A (affineTruncGEZeroπ A E)

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.DerivedQCoh.AffineComparison

/-- The specified affine comparison is invertible for arbitrary complexes with
quasi-coherent homology. The lower-truncation comparison uses affine vanishing
and preservation of countable products; naturality identifies its composite
with the original comparison followed by sections of the truncation map. -/
theorem affineHomologyZeroComparison_isIso_unbounded
    (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    IsIso (affineHomologyZeroComparison A E) := by
  let p := (DerivedCategory.homologyFunctor (ModuleCat A) 0).map
    ((affineGlobalSections A).map (affineTruncGEZeroπ A E))
  let q := (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).map
    ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).map
      (affineTruncGEZeroπ A E).hom)
  letI : IsIso p := affineGlobalSections_lowerTruncation_homologyMap_isIso A E
  letI := affineHomologyZeroComparison_isIso A (affineTruncGEZero A E)
  have htr : IsIso ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).map
      (affineTruncGEZeroπ A E).hom) :=
    DerivedCategory.TruncGE.homologyMap_isIso E.obj 0 0 le_rfl
  haveI : IsIso q :=
    @Functor.map_isIso _ _ _ _ _ _ (AlgebraicGeometry.moduleSpecΓFunctor (R := A)) _ htr
  haveI : IsIso (affineHomologyZeroComparison A E ≫ q) := by
    rw [← affineHomologyZeroComparison_naturality A (affineTruncGEZeroπ A E)]
    exact IsIso.comp_isIso' (inferInstance : IsIso p)
      (inferInstance : IsIso (affineHomologyZeroComparison A (affineTruncGEZero A E)))
  exact IsIso.of_isIso_comp_right (affineHomologyZeroComparison A E) q

end AlgebraicGeometry.Scheme.DerivedQCoh.AffineComparison
