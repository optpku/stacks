module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived comparison after forgetting module structure

@stack 0D6J

This module owns the reusable comparison from derived module sections to derived sections of the
underlying additive sheaf.  The source-facing statement is split into homotopy models, units, the
canonical comparison morphism, and its isomorphism companions so downstream files can reuse the
actual morphism rather than reconstructing a private chapter proof.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape Opposite

noncomputable section

-- Local instance justification (defeq pin): use the standard derived-category model
-- already fixed explicitly by ModuleDerived and moduleLocalization.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

universe z u v w

namespace RingedSite.Hom.ModuleSections

open Underlying

variable (X : RingedSite.{u, v, w})
variable [UnivLE.{max u v, z}]
variable [HasSheafify X.siteTopology AddCommGrpCat.{z}]
variable [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}]
variable [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable [Functor.HasRightDerivedFunctor
  (moduleGlobalSectionsToDerived.{z} X) (ModuleQis.{z} X)]
variable [Functor.HasRightDerivedFunctor (globalToDerived X)
  (HomotopyCategory.quasiIso
    (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ))]

/-- The homotopy-level source of the global forgetful comparison. -/
@[stacks 0D6J "global forgetful source"]
noncomputable abbrev globalSource :
    HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤
      DerivedCategory AddCommGrpCat.{z} :=
  moduleGlobalSectionsToDerived.{z} X

/-- The homotopy-level target of the global forgetful comparison. -/
@[stacks 0D6J "global forgetful target"]
noncomputable abbrev globalTarget :
    HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤
      DerivedCategory AddCommGrpCat.{z} :=
  (underlyingAbelianSheafFunctor.{z} X).mapHomotopyCategory (up ℤ) ⋙
    globalToDerived X

/-- The derived source of the global forgetful comparison. -/
@[stacks 0D6J "derived global forgetful source"]
noncomputable abbrev globalSourceDerived :
    ModuleDerived.{z} X ⥤ DerivedCategory AddCommGrpCat.{z} :=
  Functor.totalRightDerived (moduleGlobalSectionsToDerived.{z} X)
    (moduleLocalization.{z} X) (ModuleQis.{z} X)

/-- The derived target of the global forgetful comparison. -/
@[stacks 0D6J "derived global forgetful target"]
noncomputable abbrev globalTargetDerived :
    ModuleDerived.{z} X ⥤ DerivedCategory AddCommGrpCat.{z} :=
  (underlyingAbelianSheafFunctor.{z} X).mapDerivedCategory ⋙
    globalDerived X

/-- The canonical right-derived unit for the global forgetful source. -/
@[stacks 0D6J "global forgetful source unit"]
noncomputable def globalSourceUnit :
    globalSource X ⟶
      (DerivedCategory.Qh :
        HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleDerived.{z} X) ⋙
        globalSourceDerived X :=
  Functor.totalRightDerivedUnit
    (moduleGlobalSectionsToDerived.{z} X)
    (DerivedCategory.Qh :
      HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleDerived.{z} X)
    (ModuleQis.{z} X)

/-- The canonical right-derived unit for the additive homotopy target. -/
@[stacks 0D6J "global forgetful target unit"]
noncomputable def globalTargetUnit :
    globalTarget X ⟶
      (DerivedCategory.Qh :
        HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleDerived.{z} X) ⋙
        globalTargetDerived X :=
  Functor.whiskerLeft
      ((underlyingAbelianSheafFunctor.{z} X).mapHomotopyCategory (up ℤ))
      (Functor.totalRightDerivedUnit
        (globalToDerived X)
        (DerivedCategory.Qh :
          HomotopyCategory (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ) ⥤
            DerivedCategory (Sheaf X.siteTopology AddCommGrpCat.{z}))
        (HomotopyCategory.quasiIso
          (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ))) ≫
    (Functor.associator
      ((underlyingAbelianSheafFunctor.{z} X).mapHomotopyCategory (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ) ⥤
          DerivedCategory (Sheaf X.siteTopology AddCommGrpCat.{z}))
      (globalDerived X)).inv ≫
    Functor.whiskerRight
      ((underlyingAbelianSheafFunctor.{z} X).mapDerivedCategoryFactorsh.inv :
        (underlyingAbelianSheafFunctor.{z} X).mapHomotopyCategory (up ℤ) ⋙
            DerivedCategory.Qh ⟶
          (DerivedCategory.Qh :
            HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleDerived.{z} X) ⋙
            (underlyingAbelianSheafFunctor.{z} X).mapDerivedCategory)
      (globalDerived X) ≫
    (Functor.associator
      (DerivedCategory.Qh :
        HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleDerived.{z} X)
      (underlyingAbelianSheafFunctor.{z} X).mapDerivedCategory
      (globalDerived X)).hom

/-- The global derived target is equipped with its canonical right-derived-functor witness. -/
@[stacks 0D6J "global forgetful target model"]
noncomputable instance globalTarget_isRightDerived :
    (globalTargetDerived X).IsRightDerivedFunctor
      (globalTargetUnit X) (ModuleQis.{z} X) := sorry

/-- The global derived source is equipped with its canonical right-derived-functor witness. -/
@[stacks 0D6J "global forgetful source model"]
noncomputable instance globalSource_isRightDerived :
    (globalSourceDerived X).IsRightDerivedFunctor
      (globalSourceUnit X) (ModuleQis.{z} X) := by
  exact Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
    (moduleGlobalSectionsToDerived.{z} X) (moduleLocalization.{z} X) (ModuleQis.{z} X)

/-- The derived global forgetful comparison as a reusable natural isomorphism. -/
@[stacks 0D6J "derived global forgetful comparison isomorphism"]
noncomputable def globalIso :
    globalSourceDerived X ≅ globalTargetDerived X :=
  Functor.rightDerivedNatIso
    (globalSourceDerived X) (globalTargetDerived X)
    (globalSourceUnit X) (globalTargetUnit X)
    (ModuleQis.{z} X)
    (globalCompIso X)

/-- The forward morphism of the derived global forgetful isomorphism. -/
@[stacks 0D6J "derived global forgetful comparison"]
noncomputable abbrev globalComparison :
    globalSourceDerived X ⟶ globalTargetDerived X :=
  (globalIso X).hom

/-- The global comparison satisfies the right-derived universal-property equation. -/
@[stacks 0D6J "global derived comparison factorization", reassoc (attr := simp)]
lemma globalComparison_fac :
    globalSourceUnit X ≫
        Functor.whiskerLeft
          (DerivedCategory.Qh :
            HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleDerived.{z} X)
          (globalComparison X) =
      (globalCompIso X).hom ≫
        globalTargetUnit X := by
  exact Functor.rightDerivedNatTrans_fac
    (globalSourceDerived X) (globalTargetDerived X)
    (globalSourceUnit X) (globalTargetUnit X) (ModuleQis.{z} X)
    (globalCompIso X).hom

/-- The global comparison factorization equation at a homotopy object. -/
@[stacks 0D6J "global derived comparison factorization component"]
theorem globalComparison_fac_app
    (M : HomotopyCategory (ModuleCat.{z} X) (up ℤ)) :
    (globalSourceUnit X).app M ≫
        (globalComparison X).app
          ((DerivedCategory.Qh :
            HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleDerived.{z} X).obj M) =
      (globalCompIso X).hom.app M ≫
        (globalTargetUnit X).app M := by
  exact congrArg (fun τ ↦ τ.app M) (globalComparison_fac X)

/-- The inverse global comparison satisfies the reverse right-derived factorization equation. -/
@[stacks 0D6J "global derived comparison reverse factorization", reassoc (attr := simp)]
lemma globalComparison_inv_fac :
    globalTargetUnit X ≫
        Functor.whiskerLeft
          (DerivedCategory.Qh :
            HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleDerived.{z} X)
          (globalIso X).inv =
      (globalCompIso X).inv ≫
        globalSourceUnit X := by
  exact Functor.rightDerivedNatTrans_fac
    (globalTargetDerived X) (globalSourceDerived X)
    (globalTargetUnit X) (globalSourceUnit X) (ModuleQis.{z} X)
    (globalCompIso X).inv

/-- The reverse global comparison factorization at a homotopy object. -/
@[stacks 0D6J "global derived comparison reverse factorization component"]
theorem globalComparison_inv_fac_app
    (M : HomotopyCategory (ModuleCat.{z} X) (up ℤ)) :
    (globalTargetUnit X).app M ≫
        (globalIso X).inv.app
          ((DerivedCategory.Qh :
            HomotopyCategory (ModuleCat.{z} X) (up ℤ) ⥤ ModuleDerived.{z} X).obj M) =
      (globalCompIso X).inv.app M ≫
        (globalSourceUnit X).app M := by
  exact congrArg (fun τ ↦ τ.app M) (globalComparison_inv_fac X)

/-- The homotopy-level global bridge at one module complex. -/
@[stacks 0D6J "global homotopy bridge component"]
noncomputable abbrev globalHomotopyAppIso
    (M : HomotopyCategory (ModuleCat.{z} X) (up ℤ)) :
    (globalSource X).obj M ≅ (globalTarget X).obj M :=
  (globalCompIso X).app M

/-- The derived global forgetful comparison at a module complex. -/
@[stacks 0D6J "derived global forgetful comparison component"]
noncomputable abbrev globalAppIso (K : ModuleDerived.{z} X) :
    (globalSourceDerived X).obj K ≅ (globalTargetDerived X).obj K :=
  (globalIso X).app K

section ModuleForget

variable [UnivLE.{u, w}] [UnivLE.{u, z}]
variable [IsGrothendieckAbelian (ModuleCat.{z} X)]

attribute [local instance] moduleGlobalSectionsFunctor_additive
  moduleGlobalSectionsAdditiveFunctor_additive
  moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor

/-- Forgetting coefficients identifies the homotopy global-sections model with the derived
forgetful functor after module-valued global sections. -/
def globalModuleForgetIso :
    moduleGlobalSectionsToDerived.{z}
        X ≅
      moduleGlobalSectionsToModuleDerived.{z}
          X ⋙
        (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).mapDerivedCategory :=
  let site := X
  let forget := forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}
  -- Local instance justification (defeq pin): the homotopy composition comparison must use the named module global-sections additive structure at this coefficient site.
  letI : (moduleGlobalSectionsFunctor.{z} site).Additive :=
    moduleGlobalSectionsFunctor_additive site
  Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryIso (ModuleSections.globalSectionsForgetIso site).symm)
      DerivedCategory.Qh ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso
        (Iso.refl (moduleGlobalSectionsFunctor.{z} site ⋙ forget)) (up ℤ)).symm
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((moduleGlobalSectionsFunctor.{z} site).mapHomotopyCategory (up ℤ))
      forget.mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ _ _).symm

/-- The canonical comparison from derived additive sections to forgotten derived
coefficient-module sections, defined by the right-derived universal property. -/
def globalModuleForgetComparison :
    ModuleSections.globalSourceDerived.{z}
        X ⟶
      moduleDerivedGlobalSections.{z}
          X ⋙
        (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).mapDerivedCategory :=
  let site := X
  let forget := forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}
  -- Local instance justification (defeq pin): the universal comparison uses the existing canonical right-derived source unit on this coefficient site.
  letI : (ModuleSections.globalSourceDerived.{z} site).IsRightDerivedFunctor
      (ModuleSections.globalSourceUnit.{z} site) (ModuleQis.{z} site) :=
    ModuleSections.globalSource_isRightDerived.{z} site
  (ModuleSections.globalSourceDerived.{z} site).rightDerivedDesc
    (ModuleSections.globalSourceUnit.{z} site) (ModuleQis.{z} site)
    (moduleDerivedGlobalSections.{z} site ⋙ forget.mapDerivedCategory)
    ((globalModuleForgetIso X).hom ≫
      Functor.whiskerRight
        (Functor.totalRightDerivedUnit (moduleGlobalSectionsToModuleDerived.{z} site)
          (moduleLocalization.{z} site) (ModuleQis.{z} site)) forget.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom)

omit [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
  [Functor.HasRightDerivedFunctor (globalToDerived X)
    (HomotopyCategory.quasiIso (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ))] in
/-- The fixed right-derived coefficient-forgetting comparison is invertible.
This is the unbounded exact-forgetting compatibility obligation; no comparison
morphism or derived object is chosen from this proposition. -/
theorem globalModuleForgetComparison_isIso :
    IsIso (globalModuleForgetComparison X) := sorry

/-! Components and cochain-level comparisons for arbitrary module complexes. -/

/-- The canonical coefficient-forgetting comparison at a derived module object. -/
noncomputable abbrev globalModuleForgetComparisonApp
    (K : ModuleDerived.{z} X) :
    (globalSourceDerived X).obj K ⟶
      (moduleDerivedGlobalSections.{z} X ⋙
        (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).mapDerivedCategory).obj K :=
  (globalModuleForgetComparison X).app K

omit [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
  [Functor.HasRightDerivedFunctor (globalToDerived X)
    (HomotopyCategory.quasiIso (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ))] in
/-- Naturality of the canonical coefficient-forgetting comparison. -/
lemma globalModuleForgetComparison_naturality
    {K L : ModuleDerived.{z} X} (g : K ⟶ L) :
    (globalSourceDerived X).map g ≫
        globalModuleForgetComparisonApp X L =
      globalModuleForgetComparisonApp X K ≫
        ((moduleDerivedGlobalSections.{z} X ⋙
          (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).mapDerivedCategory).map g) := by
  exact (globalModuleForgetComparison X).naturality g

/-- The coefficient-forgetting comparison on cohomology, as a natural transformation
on all unbounded module complexes. -/
def globalComplexForgetComparisonNatTrans (degree : ℤ) :
    Functor.RightDerived.Homotopy.cochainCohomologyFunctor
        (moduleGlobalSectionsAdditiveFunctor.{z} X) degree ⟶
      Functor.RightDerived.Homotopy.cochainCohomologyFunctor
          (moduleGlobalSectionsFunctor.{z} X) degree ⋙
        forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z} :=
  Functor.whiskerRight
      (Functor.whiskerLeft
        (DerivedCategory.Q : CochainComplex (ModuleCat.{z} X) ℤ ⥤ ModuleDerived.{z} X)
        (globalModuleForgetComparison X))
      (DerivedCategory.homologyFunctor AddCommGrpCat.{z} degree) ≫
    Functor.whiskerLeft
      ((DerivedCategory.Q : CochainComplex (ModuleCat.{z} X) ℤ ⥤ ModuleDerived.{z} X) ⋙
        moduleDerivedGlobalSections.{z} X)
      (Functor.MapDerivedCategory.homologyFunctorIso
        (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}) degree).hom

/-- The canonical additive-to-coefficient comparison for an arbitrary module-valued
cochain complex and an arbitrary integer degree. -/
noncomputable def globalComplexForgetComparison
    (K : CochainComplex (ModuleCat.{z} X) ℤ) (degree : ℤ) :
    Functor.RightDerived.Homotopy.cochainCohomology
        (moduleGlobalSectionsAdditiveFunctor.{z} X) K degree ⟶
      (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).obj
        (Functor.RightDerived.Homotopy.cochainCohomology
          (moduleGlobalSectionsFunctor.{z} X) K degree) :=
  (globalComplexForgetComparisonNatTrans X degree).app K

omit [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
  [Functor.HasRightDerivedFunctor (globalToDerived X)
    (HomotopyCategory.quasiIso (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ))] in
/-- Forgetting the global-section coefficient ring preserves the hypercohomology
of every unbounded module complex, in every integer degree. -/
theorem globalComplexForgetComparison_isIso
    (K : CochainComplex (ModuleCat.{z} X) ℤ) (degree : ℤ) :
    IsIso (globalComplexForgetComparison X K degree) := by
  letI := globalModuleForgetComparison_isIso X
  change IsIso
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{z} degree).map
        ((globalModuleForgetComparison X).app (DerivedCategory.Q.obj K)) ≫
      (Functor.MapDerivedCategory.homologyIso
        (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z})
        ((moduleDerivedGlobalSections.{z} X).obj (DerivedCategory.Q.obj K)) degree).hom)
  exact IsIso.comp_isIso'
    (((DerivedCategory.homologyFunctor AddCommGrpCat.{z} degree).mapIso
      ((asIso (globalModuleForgetComparison X)).app (DerivedCategory.Q.obj K))).isIso_hom)
    (Iso.isIso_hom _)

omit [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
  [Functor.HasRightDerivedFunctor (globalToDerived X)
    (HomotopyCategory.quasiIso (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ))] in
/-- The cohomology comparison commutes with every cochain map. -/
lemma globalComplexForgetComparison_naturality
    {K L : CochainComplex (ModuleCat.{z} X) ℤ} (g : K ⟶ L) (degree : ℤ) :
    Functor.RightDerived.Homotopy.cochainCohomologyMap
          (moduleGlobalSectionsAdditiveFunctor.{z} X) g degree ≫
        globalComplexForgetComparison X L degree =
      globalComplexForgetComparison X K degree ≫
        (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).map
          (Functor.RightDerived.Homotopy.cochainCohomologyMap
            (moduleGlobalSectionsFunctor.{z} X) g degree) := by
  exact (globalComplexForgetComparisonNatTrans X degree).naturality g

/-- The existing right-derived comparison identifies derived sections of the
underlying additive complex with additive-valued derived module sections. -/
def globalUnderlyingComplexIso :
    (underlyingAbelianSheafFunctor.{z} X).mapHomologicalComplex (up ℤ) ⋙
        Functor.RightDerived.Homotopy.cochainFunctor
          (Sheaf.Γ X.siteTopology AddCommGrpCat.{z}) ≅
      Functor.RightDerived.Homotopy.cochainFunctor
        (moduleGlobalSectionsAdditiveFunctor.{z} X) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (underlyingAbelianSheafFunctor.{z} X).mapDerivedCategoryFactors.symm
      (globalDerived X) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (DerivedCategory.Q : CochainComplex (ModuleCat.{z} X) ℤ ⥤ ModuleDerived.{z} X)
      (globalIso X).symm

set_option backward.isDefEq.respectTransparency false in
/-- The cochain comparison uses the canonical localization square and the inverse
of the existing right-derived comparison. -/
lemma globalUnderlyingComplexIso_hom_app (K : CochainComplex (ModuleCat.{z} X) ℤ) :
    (globalUnderlyingComplexIso X).hom.app K =
      (globalDerived X).map
          ((underlyingAbelianSheafFunctor.{z} X).mapDerivedCategoryFactors.inv.app K) ≫
        (globalAppIso X (DerivedCategory.Q.obj K)).inv := by
  simp only [globalUnderlyingComplexIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, globalAppIso, Iso.app_inv]

/-- The additive-sheaf-to-coefficient comparison as a natural transformation on
arbitrary module complexes, in any integer degree. -/
def globalUnderlyingComplexForgetComparisonNatTrans (degree : ℤ) :
    (underlyingAbelianSheafFunctor.{z} X).mapHomologicalComplex (up ℤ) ⋙
        Functor.RightDerived.Homotopy.cochainCohomologyFunctor
          (Sheaf.Γ X.siteTopology AddCommGrpCat.{z}) degree ⟶
      Functor.RightDerived.Homotopy.cochainCohomologyFunctor
          (moduleGlobalSectionsFunctor.{z} X) degree ⋙
        forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z} :=
  Functor.whiskerRight (globalUnderlyingComplexIso X).hom
      (DerivedCategory.homologyFunctor AddCommGrpCat.{z} degree) ≫
    globalComplexForgetComparisonNatTrans X degree

/-- Compare the hypercohomology of the actual underlying additive complex with
the underlying additive group of module-valued hypercohomology. -/
def globalUnderlyingComplexForgetComparison
    (K : CochainComplex (ModuleCat.{z} X) ℤ) (degree : ℤ) :
    Functor.RightDerived.Homotopy.cochainCohomology
        (Sheaf.Γ X.siteTopology AddCommGrpCat.{z})
        (((underlyingAbelianSheafFunctor.{z} X).mapHomologicalComplex (up ℤ)).obj K)
        degree ⟶
      (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).obj
        (Functor.RightDerived.Homotopy.cochainCohomology
          (moduleGlobalSectionsFunctor.{z} X) K degree) :=
  (globalUnderlyingComplexForgetComparisonNatTrans X degree).app K

set_option backward.isDefEq.respectTransparency false in
/-- Component formula for the additive-sheaf-to-module hypercohomology bridge. -/
lemma globalUnderlyingComplexForgetComparison_def
    (K : CochainComplex (ModuleCat.{z} X) ℤ) (degree : ℤ) :
    globalUnderlyingComplexForgetComparison X K degree =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{z} degree).map
          ((globalDerived X).map
              ((underlyingAbelianSheafFunctor.{z} X).mapDerivedCategoryFactors.inv.app K) ≫
            (globalAppIso X (DerivedCategory.Q.obj K)).inv ≫
            (globalModuleForgetComparison X).app (DerivedCategory.Q.obj K)) ≫
        (Functor.MapDerivedCategory.homologyIso
          (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z})
          ((moduleDerivedGlobalSections.{z} X).obj (DerivedCategory.Q.obj K)) degree).hom := by
  change (DerivedCategory.homologyFunctor AddCommGrpCat.{z} degree).map
        ((globalUnderlyingComplexIso X).hom.app K) ≫
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{z} degree).map
          ((globalModuleForgetComparison X).app (DerivedCategory.Q.obj K)) ≫
        (Functor.MapDerivedCategory.homologyIso
          (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z})
          ((moduleDerivedGlobalSections.{z} X).obj (DerivedCategory.Q.obj K)) degree).hom) = _
  rw [globalUnderlyingComplexIso_hom_app]
  simp only [Functor.map_comp, Category.assoc]

/-- Underlying additive-sheaf and module-valued hypercohomology agree for every
unbounded module complex, with no boundedness restriction on the degree. -/
theorem globalUnderlyingComplexForgetComparison_isIso
    (K : CochainComplex (ModuleCat.{z} X) ℤ) (degree : ℤ) :
    IsIso (globalUnderlyingComplexForgetComparison X K degree) := by
  change IsIso
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{z} degree).map
        ((globalUnderlyingComplexIso X).hom.app K) ≫
      globalComplexForgetComparison X K degree)
  exact IsIso.comp_isIso'
    (((DerivedCategory.homologyFunctor AddCommGrpCat.{z} degree).mapIso
      ((globalUnderlyingComplexIso X).app K)).isIso_hom)
    (globalComplexForgetComparison_isIso X K degree)

/-! The following objectwise form is the replacement for derived precomposition by
the underlying-sheaf functor.  It is built from the canonical unbounded comparison
above; no preservation of injective objects by the forgetful functor is assumed. -/

noncomputable def globalUnderlyingModuleCohomologyIso
    (M : ModuleCat.{z} X) (q : ℕ)
    [HasInjectiveResolutions (Sheaf X.siteTopology AddCommGrpCat.{z})]
    [IsGrothendieckAbelian (Sheaf X.siteTopology AddCommGrpCat.{z})] :
    ((Sheaf.Γ X.siteTopology AddCommGrpCat.{z}).rightDerived q).obj
        ((underlyingAbelianSheafFunctor.{z} X).obj M) ≅
      (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).obj
        (((moduleGlobalSectionsFunctor.{z} X).rightDerived q).obj M) := by
  let K := (CochainComplex.singleFunctor (ModuleCat.{z} X) 0).obj M
  let G := underlyingAbelianSheafFunctor.{z} X
  let Γ := Sheaf.Γ X.siteTopology AddCommGrpCat.{z}
  let forget := forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}
  letI : IsIso (globalUnderlyingComplexForgetComparison X K (q : ℤ)) :=
    globalUnderlyingComplexForgetComparison_isIso X K (q : ℤ)
  let sourceIso :
      Functor.RightDerived.Homotopy.cochainCohomology Γ
          (G.mapHomologicalComplex (up ℤ) |>.obj K) (q : ℤ) ≅
        (Γ.rightDerived q).obj (G.obj M) :=
    (Functor.RightDerived.Homotopy.cochainCohomologyFunctor Γ (q : ℤ)).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex G (up ℤ) 0).app M) ≪≫
      (Functor.RightDerived.Homotopy.singleHomologyIso Γ q).app (G.obj M)
  exact sourceIso.symm ≪≫
    asIso (globalUnderlyingComplexForgetComparison X K (q : ℤ)) ≪≫
    forget.mapIso ((Functor.RightDerived.Homotopy.singleHomologyIso
      (moduleGlobalSectionsFunctor.{z} X) q).app M)

/-- The additive-sheaf-to-module hypercohomology bridge is natural in every
cochain morphism, including brutal-stage inclusions and maps of single complexes. -/
lemma globalUnderlyingComplexForgetComparison_naturality
    {K L : CochainComplex (ModuleCat.{z} X) ℤ} (g : K ⟶ L) (degree : ℤ) :
    Functor.RightDerived.Homotopy.cochainCohomologyMap
          (Sheaf.Γ X.siteTopology AddCommGrpCat.{z})
          (((underlyingAbelianSheafFunctor.{z} X).mapHomologicalComplex (up ℤ)).map g)
          degree ≫ globalUnderlyingComplexForgetComparison X L degree =
      globalUnderlyingComplexForgetComparison X K degree ≫
        (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).map
          (Functor.RightDerived.Homotopy.cochainCohomologyMap
            (moduleGlobalSectionsFunctor.{z} X) g degree) := by
  exact (globalUnderlyingComplexForgetComparisonNatTrans X degree).naturality g

end ModuleForget

end RingedSite.Hom.ModuleSections
