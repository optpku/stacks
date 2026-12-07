module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Cohomology
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Underlying additive derived sections

Derived sections of module sheaves can be compared with the derived sections of their
underlying additive sheaves. These comparisons factor through the forgetful functors
on the categories of section modules.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleSections

variable (X : RingedSite.{u, v, w})

namespace Underlying

/-- The homotopy-to-derived additive sections functor over `U`. -/
@[stacks 0D6J "underlying additive sections on homotopy categories"]
abbrev sectionsToDerived (U : X.carrier) :
    HomotopyCategory (RingedSite.ModuleCat.{z} X) (up ℤ) ⥤
      DerivedCategory AddCommGrpCat.{z} :=
  Functor.Homotopy.toDerived (sections X U)

end Underlying

/-- Finite limits are preserved by the section-module forgetful functor at the fixed coefficient
universe used by the derived section API. -/
@[stacks 0D6J "section-module forgetful finite limits"]
noncomputable instance sectionForget_preservesFiniteLimits (U : X.carrier) :
    PreservesFiniteLimits (sectionForget.{z} X U) := by
  change PreservesFiniteLimits
    (forget₂ (_root_.ModuleCat.{z} (X.structureSheaf.1.obj (op U))) AddCommGrpCat.{z})
  infer_instance

/-- Finite colimits are preserved by the section-module forgetful functor at the fixed coefficient
universe used by the derived section API. -/
@[stacks 0D6J "section-module forgetful finite colimits"]
noncomputable instance sectionForget_preservesFiniteColimits (U : X.carrier) :
    PreservesFiniteColimits (sectionForget.{z} X U) := by
  change PreservesFiniteColimits
    (forget₂ (_root_.ModuleCat.{z} (X.structureSheaf.1.obj (op U))) AddCommGrpCat.{z})
  constructor
  intro J _ _
  exact @_root_.ModuleCat.forget₂PreservesColimitsOfShape
    (X.structureSheaf.1.obj (op U)) _ J _
    (inferInstance : HasColimitsOfShape J AddCommGrpCat.{z})

namespace Underlying

/-- The additive sections functor admits its canonical right-derived-functor witness. -/
@[stacks 0D6J "underlying additive sections right-derived model"]
instance sectionsToDerived_hasRightDerivedFunctor
    [UnivLE.{max u v, z}] [IsGrothendieckAbelian (RingedSite.ModuleCat.{z} X)] (U : X.carrier) :
    Functor.HasRightDerivedFunctor
      (sectionsToDerived.{z} X U) (ModuleQis.{z} X) := by
  letI : (sections.{z} X U).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact Functor.RightDerived.KInjective.hasDerived (sections.{z} X U)

/-- The total right-derived additive sections functor over `U`. -/
@[stacks 0D6J "underlying additive derived sections"]
noncomputable abbrev sectionsDerived (U : X.carrier)
    [UnivLE.{max u v, z}]
    [Functor.HasRightDerivedFunctor
      (sectionsToDerived.{z} X U) (ModuleQis.{z} X)] :
    ModuleDerived.{z} X ⥤ DerivedCategory AddCommGrpCat.{z} :=
  @Functor.totalRightDerived
    (ModuleHomotopy.{z} X) (ModuleDerived.{z} X) (DerivedCategory AddCommGrpCat.{z})
    inferInstance inferInstance inferInstance
    (sectionsToDerived.{z} X U) (moduleLocalization.{z} X)
    (ModuleQis.{z} X) inferInstance
    inferInstance


/-! These interfaces use the caller's actual derived category. In particular, they
apply to native coefficients on a large site, without `ModuleDerived`'s universe
inequality. The only resolution input is Grothendieck abelianness. -/

section Native

set_option backward.isDefEq.respectTransparency false

universe κ δ

variable [Abelian (RingedSite.ModuleCat.{z} X)]
variable [HasDerivedCategory.{δ} (RingedSite.ModuleCat.{z} X)]
variable [IsGrothendieckAbelian.{κ} (RingedSite.ModuleCat.{z} X)]

-- Use the addition of the supplied abelian structure consistently in all complexes.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

local instance nativeSections_additive (U : X.carrier) :
    (sections.{z} X U).Additive := by
  letI : PreservesFiniteLimits (sections.{z} X U) := by
    dsimp only [sections]
    infer_instance
  letI : (sections.{z} X U).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  exact Functor.additive_of_preserves_binary_products _

/-- Objectwise additive sections using the specified K-injective replacement in
the original coefficient universe. -/
abbrev nativeSectionsDerived (U : X.carrier) :
    DerivedCategory (RingedSite.ModuleCat.{z} X) ⥤ DerivedCategory AddCommGrpCat.{z} :=
  Functor.KInjectiveModel.derived.{κ} (sections.{z} X U)

/-- The native objectwise unit is sections of the actual replacement augmentation. -/
abbrev nativeSectionsUnit (U : X.carrier) :
    (sections.{z} X U).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ nativeSectionsDerived.{z} X U :=
  Functor.KInjectiveModel.unit (sections.{z} X U)

/-- The native objectwise computation is a factorization through localization,
with the specified replacement complex on the right. -/
def nativeSectionsModelIso (U : X.carrier) :
    DerivedCategory.Q ⋙ nativeSectionsDerived.{z} X U ≅
      Functor.KInjectiveModel.cochain (sections.{z} X U) :=
  Functor.KInjectiveModel.fac (sections.{z} X U)

/-- The unit computes by the actual augmentation, not by a selected isomorphism. -/
theorem nativeSectionsUnit_model (U : X.carrier)
    (K : CochainComplex (RingedSite.ModuleCat.{z} X) ℤ) :
    (nativeSectionsUnit.{z} X U).app K ≫ (nativeSectionsModelIso.{z} X U).hom.app K =
      DerivedCategory.Q.map (((sections.{z} X U).mapHomologicalComplex (up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κ}
          (RingedSite.ModuleCat.{z} X)).app K)) := by
  simp [nativeSectionsUnit, nativeSectionsModelIso, Functor.KInjectiveModel.unit,
    Functor.KInjectiveModel.ordinaryCochain, Category.assoc]

/-- Homotopic maps of representatives induce the same native derived sections map. -/
theorem nativeSectionsDerived_homotopy (U : X.carrier)
    {K L : CochainComplex (RingedSite.ModuleCat.{z} X) ℤ}
    {f g : K ⟶ L} (h : Homotopy f g) :
    (nativeSectionsDerived.{z} X U).map (DerivedCategory.Q.map f) =
      (nativeSectionsDerived.{z} X U).map (DerivedCategory.Q.map g) := by
  rw [DerivedCategory.Q_map_eq_of_homotopy _ h]


/-- The native model maps to the existing total-derived sections functor through
the specified unit comparison, also when the site is larger than its coefficients. -/
def nativeSectionsComparison (U : X.carrier) :
    nativeSectionsDerived.{z} X U ⟶
      Functor.RightDerived.Homotopy.functor (sections.{z} X U) :=
  Functor.KInjectiveModel.Homotopy.extensionDesc
    (sections.{z} X U)
    (Functor.RightDerived.Homotopy.functor (sections.{z} X U))
    (Functor.RightDerived.Homotopy.unit (sections.{z} X U))

/-- The specified native comparison is invertible by K-injective universal properties. -/
theorem nativeSectionsComparison_isIso (U : X.carrier) :
    IsIso (nativeSectionsComparison.{z} X U) :=
by
  letI : (Functor.RightDerived.Homotopy.functor (sections.{z} X U)).IsRightDerivedFunctor
      (Functor.RightDerived.Homotopy.unit (sections.{z} X U))
      (HomotopyCategory.quasiIso
        (RingedSite.ModuleCat.{z} X) (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived (sections.{z} X U))
      (DerivedCategory.Qh :
        HomotopyCategory (RingedSite.ModuleCat.{z} X) (up ℤ) ⥤
          DerivedCategory (RingedSite.ModuleCat.{z} X))
      (HomotopyCategory.quasiIso (RingedSite.ModuleCat.{z} X) (up ℤ))
  let e := Functor.KInjectiveModel.Homotopy.isoOfModel
    (sections.{z} X U) (Functor.RightDerived.Homotopy.functor (sections.{z} X U))
    (Functor.RightDerived.Homotopy.unit (sections.{z} X U))
  have h : nativeSectionsComparison.{z} X U = e.hom := by
    apply (Functor.KInjectiveModel.derived.{κ} (sections.{z} X U)).rightDerived_ext
      (Functor.KInjectiveModel.Homotopy.unit (sections.{z} X U))
      (HomotopyCategory.quasiIso (RingedSite.ModuleCat.{z} X) (up ℤ))
    change Functor.KInjectiveModel.Homotopy.unit (sections.{z} X U) ≫
        Functor.whiskerLeft DerivedCategory.Qh
          (Functor.KInjectiveModel.Homotopy.extensionDesc
            (sections.{z} X U)
            (Functor.RightDerived.Homotopy.functor (sections.{z} X U))
            (Functor.RightDerived.Homotopy.unit (sections.{z} X U))) = _
    rw [Functor.KInjectiveModel.Homotopy.extensionDesc_fac]
    symm
    dsimp only [e, Functor.KInjectiveModel.Homotopy.isoOfModel,
      Functor.rightDerivedUnique, Functor.rightDerivedNatIso]
    simpa only [Category.id_comp, Iso.refl_hom] using
      (Functor.rightDerivedNatTrans_fac
        (Functor.KInjectiveModel.derived.{κ} (sections.{z} X U))
        (Functor.RightDerived.Homotopy.functor (sections.{z} X U))
        (Functor.KInjectiveModel.Homotopy.unit (sections.{z} X U))
        (Functor.RightDerived.Homotopy.unit (sections.{z} X U))
        (HomotopyCategory.quasiIso (RingedSite.ModuleCat.{z} X) (up ℤ)) (𝟙 _))
  rw [h]
  infer_instance

/-- The native comparison preserves the original sections unit. -/
theorem nativeSectionsComparison_unit (U : X.carrier) :
    nativeSectionsUnit.{z} X U ≫ Functor.whiskerLeft DerivedCategory.Q
        (nativeSectionsComparison.{z} X U) =
      Functor.RightDerived.Homotopy.cochainUnit (sections.{z} X U) :=
  by
    have h := congrArg
      (Functor.KInjectiveModel.Homotopy.extensionOnCochains
        (sections.{z} X U) (Functor.RightDerived.Homotopy.functor (sections.{z} X U)))
      (Functor.KInjectiveModel.Homotopy.extensionDesc_fac
        (sections.{z} X U) (Functor.RightDerived.Homotopy.functor (sections.{z} X U))
        (Functor.RightDerived.Homotopy.unit (sections.{z} X U)))
    rw [Functor.KInjectiveModel.Homotopy.extensionOnCochains_unit] at h
    ext K
    have hh := NatTrans.congr_app h K
    simp only [Functor.KInjectiveModel.Homotopy.extensionOnCochains,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Category.comp_id, Category.id_comp] at hh
    dsimp only [Functor.RightDerived.Homotopy.cochainUnit, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.associator_hom_app]
    erw [Category.id_comp]
    exact hh

end Native

-- Global sections is a right adjoint, so binary-product preservation supplies additivity.
local instance globalSections_additive
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}] :
    (Sheaf.Γ X.siteTopology AddCommGrpCat.{z}).Additive := by
  letI : PreservesFiniteLimits (Sheaf.Γ X.siteTopology AddCommGrpCat.{z}) := inferInstance
  letI : (Sheaf.Γ X.siteTopology AddCommGrpCat.{z}).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isRightAdjoint _
  exact Functor.additive_of_preserves_binary_products _

/-- The homotopy-to-derived global sections functor on additive sheaves. -/
@[stacks 0D6J "additive sheaf global sections on homotopy categories"]
abbrev globalToDerived
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}] :
    HomotopyCategory (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ) ⥤
      DerivedCategory AddCommGrpCat.{z} := by
  letI := globalSections_additive.{z} X
  exact Functor.Homotopy.toDerived (Sheaf.Γ X.siteTopology AddCommGrpCat.{z})

/-- Additive sheaf global sections admit a canonical right-derived-functor witness. -/
@[stacks 0D6J "additive sheaf global sections right-derived model"]
instance globalToDerived_hasRightDerivedFunctor
    [HasSheafify X.siteTopology AddCommGrpCat.{z}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}]
    [IsGrothendieckAbelian (Sheaf X.siteTopology AddCommGrpCat.{z})] :
    Functor.HasRightDerivedFunctor (globalToDerived X)
      (HomotopyCategory.quasiIso
        (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ)) := by
  letI := globalSections_additive.{z} X
  exact Functor.RightDerived.KInjective.hasDerived (Sheaf.Γ X.siteTopology AddCommGrpCat.{z})

/-- The total right-derived global sections functor on additive sheaves. -/
@[stacks 0D6J "additive sheaf derived global sections"]
noncomputable abbrev globalDerived
    [HasSheafify X.siteTopology AddCommGrpCat.{z}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}]
    [Functor.HasRightDerivedFunctor (globalToDerived X)
      (HomotopyCategory.quasiIso
        (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ))] :
    DerivedCategory (Sheaf X.siteTopology AddCommGrpCat.{z}) ⥤
      DerivedCategory AddCommGrpCat.{z} :=
  Functor.totalRightDerived (globalToDerived X)
    (DerivedCategory.Qh :
      HomotopyCategory (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ) ⥤
        DerivedCategory (Sheaf X.siteTopology AddCommGrpCat.{z}))
    (HomotopyCategory.quasiIso
      (Sheaf X.siteTopology AddCommGrpCat.{z}) (up ℤ))

/-- The module global-sections homotopy functor and the underlying additive model are canonically
identified. -/
@[stacks 0D6J "global sections underlying bridge"]
noncomputable def globalCompIso
    [UnivLE.{max u v, z}]
    [HasSheafify X.siteTopology AddCommGrpCat.{z}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}] :
    moduleGlobalSectionsToDerived.{z} X ≅
      (underlyingAbelianSheafFunctor.{z} X).mapHomotopyCategory (up ℤ) ⋙
        globalToDerived X :=
  (Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso
        (Iso.refl
          (underlyingAbelianSheafFunctor.{z} X ⋙
            Sheaf.Γ X.siteTopology AddCommGrpCat.{z})) (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory AddCommGrpCat.{z} (up ℤ) ⥤
          DerivedCategory AddCommGrpCat.{z})).symm ≪≫
    (Functor.associator
      ((underlyingAbelianSheafFunctor.{z} X).mapHomotopyCategory (up ℤ))
      ((Sheaf.Γ X.siteTopology AddCommGrpCat.{z}).mapHomotopyCategory (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory AddCommGrpCat.{z} (up ℤ) ⥤
          DerivedCategory AddCommGrpCat.{z}))

/-- The homotopy-to-derived objectwise sections functor is identified with module sections followed
by the derived forgetful functor on the section module category. -/
@[stacks 0D6J "objectwise derived sections underlying bridge"]
noncomputable def sectionsCompIso (U : X.carrier)
    [UnivLE.{max u v, z}] :
    sectionsToDerived X U ≅
      moduleSectionsToDerived.{z} X U ⋙
      (sectionForget.{z} X U).mapDerivedCategory :=
  Functor.isoWhiskerRight
      ((Functor.mapHomotopyCategoryIso (sectionsForgetIso X U)) ≪≫
        (Functor.mapHomotopyCategoryCompIso
          (Iso.refl
            (SheafOfModules.evaluation.{z} X.structureSheaf (op U) ⋙
              sectionForget.{z} X U)) (up ℤ)).symm)
      (DerivedCategory.Qh :
        HomotopyCategory AddCommGrpCat.{z} (up ℤ) ⥤
          DerivedCategory AddCommGrpCat.{z}) ≪≫
    (Functor.associator
      ((SheafOfModules.evaluation.{z} X.structureSheaf (op U)).mapHomotopyCategory
        (up ℤ))
      ((sectionForget.{z} X U).mapHomotopyCategory (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory AddCommGrpCat.{z} (up ℤ) ⥤
          DerivedCategory AddCommGrpCat.{z})).symm ≪≫
    Functor.isoWhiskerLeft
      ((SheafOfModules.evaluation.{z} X.structureSheaf (op U)).mapHomotopyCategory (up ℤ))
      ((@Functor.mapDerivedCategoryFactorsh
        (_root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op U)))
        inferInstance inferInstance
        (ModuleCat.hasDerivedCategory (X.structureSheaf.obj.obj (op U)))
        AddCommGrpCat.{z} inferInstance inferInstance AddCommGrpCat.hasDerivedCategory
        (sectionForget.{z} X U) inferInstance inferInstance inferInstance).symm) ≪≫
    (Functor.associator
      ((SheafOfModules.evaluation.{z} X.structureSheaf (op U)).mapHomotopyCategory
        (up ℤ))
      (DerivedCategory.Qh :
        HomotopyCategory (_root_.ModuleCat.{z} (X.structureSheaf.1.obj (op U))) (up ℤ) ⥤
          DerivedCategory (_root_.ModuleCat.{z} (X.structureSheaf.1.obj (op U))))
      (sectionForget.{z} X U).mapDerivedCategory).symm

end Underlying

end RingedSite.Hom.ModuleSections
