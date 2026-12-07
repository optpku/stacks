module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.Monoidal.Closed.OplaxMonoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization.KInjective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Complex
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Internal Hom and localized restriction

This file owns the derived internal-Hom comparison for restriction to a localized ringed site.
The comparison is inherited from the generic oplax-monoidal internal-Hom construction, with its
coherence supplied by the monoidal restriction functor.  Its invertibility requires the concrete
derived tensor and K-injective restriction theorem; it is therefore not asserted for arbitrary
abstract monoidal structures here.
-/

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u v w z

namespace RingedSite.Hom.LocalizedRestriction.InternalHom

variable (X : RingedSite.{u, v, w}) (U : X)
variable [UnivLE.{max u v, z}]

variable [MonoidalCategory (ModuleDerived.{z} X)]
variable [BraidedCategory (ModuleDerived.{z} X)]
variable [MonoidalClosed (ModuleDerived.{z} X)]
variable [MonoidalCategory (ModuleDerived.{z} (X.localization U))]
variable [BraidedCategory (ModuleDerived.{z} (X.localization U))]
variable [MonoidalClosed (ModuleDerived.{z} (X.localization U))]
variable [Functor.Monoidal (localizedRestrictionDerived.{z} X U)]

/-- Lemma 20.42.3 (08DL): the canonical map from the derived internal Hom on a ringed site to
the internal Hom after restriction to `X.localization U`.

The tensor comparison is supplied by the chosen monoidal structure on
`localizedRestrictionDerived X U`. The `Canonical` namespace below fixes the actual derived
tensor and sheaf-valued internal Hom.
-/
@[stacks 08DL "localized restriction and derived internal Hom"]
noncomputable def comparison (K L : ModuleDerived.{z} X) :
    (localizedRestrictionDerived.{z} X U).obj ((ihom K).obj L) ⟶
      (ihom ((localizedRestrictionDerived.{z} X U).obj K)).obj
        ((localizedRestrictionDerived.{z} X U).obj L) :=
  CategoryTheory.Functor.OplaxMonoidal.InternalHom.comparison
    (localizedRestrictionDerived.{z} X U) K L

end RingedSite.Hom.LocalizedRestriction.InternalHom


namespace RingedSite.Hom.LocalizedRestriction.InternalHom.Canonical

set_option checkBinderAnnotations false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits ComplexShape
open SheafOfModules.RingedSite SheafOfModules.RingedSite.RingedSiteDerived

universe u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u₁ v₁} RingCat.{max u₁ v₁})]
variable [HasWeakSheafify J AddCommGrpCat.{max u₁ v₁}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u₁ v₁}]
variable [UnivLE.{max u₁ v₁, max u₁ v₁}]
variable (O : Sheaf J CommRingCat.{max u₁ v₁}) (U : C)
variable [HasWeakSheafify (J.over U) AddCommGrpCat.{max u₁ v₁}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u₁ v₁}]
variable [(J.over U).HasSheafCompose
  (forget₂ CommRingCat.{max u₁ v₁} RingCat.{max u₁ v₁})]
variable [SheafOfModules.Localization.HasLowerShriek.{max u₁ v₁} (ringSheaf J O)]

/-- Restriction on the fixed commutative module-sheaf presentation. -/
abbrev restriction :=
  (SheafOfModules.Localization.restriction (ringSheaf J O) U :
    ringedSiteModuleCategory J O ⥤
      ringedSiteModuleCategory (J.over U) (O.over U))

/-- Restriction on the two fixed presentations of the derived category. -/
abbrev derivedRestriction : max J O ⥤ max (J.over U) (O.over U) :=
  localizedRestrictionDerived (RingedSite.ofCommRingSheaf J O) U

/-- Restriction on the two fixed presentations of the homotopy category. -/
abbrev homotopyRestriction :
    HomotopyCategory (ringedSiteModuleCategory J O) (up ℤ) ⥤
      HomotopyCategory (ringedSiteModuleCategory (J.over U) (O.over U)) (up ℤ) :=
  (restriction O U).mapHomotopyCategory (up ℤ)

/-- The specified K-injective model stays K-injective after actual termwise restriction.
This is the geometric input in Stacks 08DL and 08JB. -/
theorem restrictedInjectiveModel_isKInjective (L : max J O) :
    CochainComplex.IsKInjective
      (((restriction O U).mapHomologicalComplex (up ℤ)).obj
        (ModuleDerived.InternalHom.injectiveModel L)) :=
  localizedRestrictionComplex_isKInjective
    (RingedSite.ofCommRingSheaf J O) U (ModuleDerived.InternalHom.injectiveModel L)

/-- The K-injective target used before restriction is still a model of the restricted object. -/
def restrictedInjectiveModelIso (L : max J O) :
    DerivedCategory.Q.obj
        (((restriction O U).mapHomologicalComplex (up ℤ)).obj
          (ModuleDerived.InternalHom.injectiveModel L)) ≅
      (derivedRestriction O U).obj L :=
  ((restriction O U).mapDerivedCategoryFactors.app
    (ModuleDerived.InternalHom.injectiveModel L)).symm ≪≫
    (restriction O U).mapDerivedCategory.mapIso
      (ModuleDerived.InternalHom.injectiveModelIso L)

/-- Strict Hom of the two actual restricted complexes in the slice presentation. -/
abbrev restrictedStrictHom
    (K I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    CochainComplex (ringedSiteModuleCategory (J.over U) (O.over U)) ℤ :=
  ((ModuleDerived.InternalHom.strictInternalHom (J := J.over U) (O := O.over U)).obj
    (Opposite.op (((restriction O U).mapHomologicalComplex (up ℤ)).obj K))).obj
      (((restriction O U).mapHomologicalComplex (up ℤ)).obj I)

/-- In each degree restriction of strict sheaf Hom is the product of the explicit
local-Hom reindexing isomorphisms. Its inverse uses product preservation by restriction. -/
def strictHomDegreeIso
    (K I : CochainComplex (ringedSiteModuleCategory J O) ℤ) (n : ℤ) :
    (restriction O U).obj
        (((ModuleDerived.InternalHom.strictInternalHom.obj (Opposite.op K)).obj I).X n) ≅
      (restrictedStrictHom O U K I).X n :=
  PreservesProduct.iso (restriction O U)
      (fun i : ℤ ↦ (ihom (K.X i)).obj (I.X (i + n))) ≪≫
    Pi.mapIso (fun i : ℤ ↦
      SheafOfModules.RingedSite.InternalHom.overLocalHomIso O U (K.X i) (I.X (i + n)))

/-- Reindexing the local-Hom sheaves commutes with the signed commutator differential.
This is an equality of actual degree maps, before localization. -/
theorem strictHomDegreeIso_comm
    (K I : CochainComplex (ringedSiteModuleCategory J O) ℤ)
    (n m : ℤ) (h : (up ℤ).Rel n m) :
    (strictHomDegreeIso O U K I n).hom ≫ (restrictedStrictHom O U K I).d n m =
      (restriction O U).map
        (((ModuleDerived.InternalHom.strictInternalHom.obj (Opposite.op K)).obj I).d n m) ≫
          (strictHomDegreeIso O U K I m).hom := by
  sorry

/-- Strict sheaf-Hom restriction with explicit degreewise reindexing in both directions. -/
def strictHomIso (K I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    ((restriction O U).mapHomologicalComplex (up ℤ)).obj
        ((ModuleDerived.InternalHom.strictInternalHom.obj (Opposite.op K)).obj I) ≅
      restrictedStrictHom O U K I :=
  HomologicalComplex.Hom.isoOfComponents (strictHomDegreeIso O U K I)
    (strictHomDegreeIso_comm O U K I)

/-- Localizing the explicit strict-Hom comparison computes restriction of the model Hom. -/
def objOfModelsRestrictionIso
    (K I : CochainComplex (ringedSiteModuleCategory J O) ℤ) :
    (derivedRestriction O U).obj
        (ModuleDerived.InternalHom.objOfModels K I) ≅
      ModuleDerived.InternalHom.objOfModels (J := J.over U) (O := O.over U)
        (((restriction O U).mapHomologicalComplex (up ℤ)).obj K)
        (((restriction O U).mapHomologicalComplex (up ℤ)).obj I) :=
  (restriction O U).mapDerivedCategoryFactors.app
      ((ModuleDerived.InternalHom.strictInternalHom.obj (Opposite.op K)).obj I) ≪≫
    DerivedCategory.Q.mapIso (strictHomIso O U K I)

/-- Actual sheaf-valued derived internal Hom commutes with restriction to a slice.
The target is computed using the restricted K-injective model, not a chosen closed structure. -/
theorem restriction_isomorphic (K L : max J O) :
    IsIsomorphic
      ((derivedRestriction O U).obj
        (ModuleDerived.InternalHom.obj K L))
      (ModuleDerived.InternalHom.obj (J := J.over U) (O := O.over U)
        ((derivedRestriction O U).obj K)
        ((derivedRestriction O U).obj L)) := by
  let F := (DerivedCategory.Q : CochainComplex (ringedSiteModuleCategory J O) ℤ ⥤
    max J O).objPreimage K
  let I := ModuleDerived.InternalHom.injectiveModel L
  letI := restrictedInjectiveModel_isKInjective O U L
  have h := ModuleDerived.InternalHom.obj_model (J := J.over U) (O := O.over U)
    ((derivedRestriction O U).obj K)
    ((derivedRestriction O U).obj L)
    (((restriction O U).mapHomologicalComplex (up ℤ)).obj F)
    (((restriction O U).mapHomologicalComplex (up ℤ)).obj I)
    (((restriction O U).mapDerivedCategoryFactors.app F).symm ≪≫
      (restriction O U).mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso K))
    (restrictedInjectiveModelIso O U L)
  obtain ⟨e⟩ := h
  exact ⟨objOfModelsRestrictionIso O U F I ≪≫ e.symm⟩

-- Pin module-level structures so the cochain and homotopy owners share the same
-- canonical data, without comparing two expanded localizations in the kernel.
local instance sliceModuleMonoidal :
    MonoidalCategory (SheafOfModules.{max u₁ v₁} ((ringSheaf J O).over U)) :=
  SheafOfModules.RingedSite.ModuleOver.monoidalCategory O U
local instance sliceModuleSymmetric :
    SymmetricCategory (SheafOfModules.{max u₁ v₁} ((ringSheaf J O).over U)) :=
  SheafOfModules.RingedSite.ModuleOver.symmetricCategory O U

/-- Localized restriction preserves K-flat complexes for the actual sheaf tensor.
One uses exact extension from the slice, its faithfulness, and the projection formula. -/
theorem restriction_isKFlat
    (K : CochainComplex (ringedSiteModuleCategory J O) ℤ) (hK : K.IsKFlat) :
    (((restriction O U).mapHomologicalComplex (up ℤ)).obj K).IsKFlat := by
  let S := Localization.lowerShriek O U
  let hS := SheafOfModules.Localization.lowerShriek.exactOfIsRightAdjoint
    (ringSheaf J O) U
  letI : S.Additive := (exactFunctor_le_additiveFunctor _ _) S hS
  letI : PreservesFiniteLimits S := hS.1
  letI : PreservesFiniteColimits S := hS.2
  letI : S.PreservesHomology := Functor.preservesHomologyOfExact S
  intro M _ hM n
  have hSM : ((S.mapHomologicalComplex (up ℤ)).obj M).Acyclic :=
    fun j ↦ (hM j).map S
  have hT := hK hSM
  have hR : ((S.mapHomologicalComplex (up ℤ)).obj
      (M ⊗ ((restriction O U).mapHomologicalComplex (up ℤ)).obj K)).Acyclic :=
    fun j ↦ (hT j).of_iso
      ((Localization.complexAdjunction O U).projectionFormulaMapIso M K)
  exact SheafOfModules.Localization.lowerShriek.reflectsExact
    (ringSheaf J O) U
    ((M ⊗ ((restriction O U).mapHomologicalComplex (up ℤ)).obj K).sc n) (hR n)

/-- Restriction on homotopy categories carries the monoidal structure descended from the
fixed totalized tensor on complexes. -/
@[implicit_reducible]
def restrictionHomotopyMonoidal :
    (homotopyRestriction O U).Monoidal := by
  letI : ((restriction O U).mapHomologicalComplex (up ℤ)).Monoidal :=
    Localization.restrictionComplexMonoidal O U
  letI : CategoryTheory.Localization.Lifting
      (HomotopyCategory.quotient (ringedSiteModuleCategory J O) (up ℤ))
      (HomologicalComplex.homotopyEquivalences _ (up ℤ))
      ((restriction O U).mapHomologicalComplex (up ℤ) ⋙
        HomotopyCategory.quotient (ringedSiteModuleCategory (J.over U) (O.over U)) (up ℤ))
      (homotopyRestriction O U) :=
    ⟨(restriction O U).mapHomotopyCategoryFactors (up ℤ)⟩
  exact CategoryTheory.Localization.Monoidal.functorMonoidalOfComp
    (HomotopyCategory.quotient (ringedSiteModuleCategory J O) (up ℤ))
    (HomologicalComplex.homotopyEquivalences _ (up ℤ))
    (homotopyRestriction O U)
    ((restriction O U).mapHomologicalComplex (up ℤ) ⋙
      HomotopyCategory.quotient (ringedSiteModuleCategory (J.over U) (O.over U)) (up ℤ))

/-- Restrict a monoidal functor to full monoidal subcategories. The structural maps are
those of the ambient functor, with only their object-membership proofs added. -/
@[implicit_reducible]
def fullSubcategoryMonoidal
    {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B]
    (P : ObjectProperty A) (Q : ObjectProperty B) [P.IsMonoidal] [Q.IsMonoidal]
    (F : A ⥤ B) [F.Monoidal]
    (h : ∀ K : P.FullSubcategory, Q (F.obj K.obj)) :
    (Q.lift (P.ι ⋙ F) h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Q.isoMk (Functor.Monoidal.εIso F)
      μIso := fun K L ↦ Q.isoMk (Functor.Monoidal.μIso F K.obj L.obj)
      μIso_hom_natural_left := fun f K ↦ by
        apply ObjectProperty.hom_ext
        exact Functor.LaxMonoidal.μ_natural_left F f.hom K.obj
      μIso_hom_natural_right := fun K f ↦ by
        apply ObjectProperty.hom_ext
        exact Functor.LaxMonoidal.μ_natural_right F K.obj f.hom
      associativity := fun K L M ↦ by
        apply ObjectProperty.hom_ext
        exact Functor.LaxMonoidal.associativity F K.obj L.obj M.obj
      left_unitality := fun K ↦ by
        apply ObjectProperty.hom_ext
        exact Functor.LaxMonoidal.left_unitality F K.obj
      right_unitality := fun K ↦ by
        apply ObjectProperty.hom_ext
        exact Functor.LaxMonoidal.right_unitality F K.obj }

/-- The actual termwise restriction, restricted to the full subcategory of K-flat objects. -/
def restrictionKFlat :
    HomotopyCategory.KFlat (ringedSiteModuleCategory J O) ⥤
      HomotopyCategory.KFlat (ringedSiteModuleCategory (J.over U) (O.over U)) :=
  (HomotopyCategory.kFlat (ringedSiteModuleCategory (J.over U) (O.over U))).lift
    ((HomotopyCategory.kFlat (ringedSiteModuleCategory J O)).ι ⋙ homotopyRestriction O U)
    (fun K ↦ restriction_isKFlat O U K.obj.as K.property)

/-- Both comparison maps on K-flat objects are inherited from actual complex restriction. -/
@[implicit_reducible]
def restrictionKFlatMonoidal : (restrictionKFlat O U).Monoidal := by
  letI : (homotopyRestriction O U).Monoidal := restrictionHomotopyMonoidal O U
  exact fullSubcategoryMonoidal
    (HomotopyCategory.kFlat (ringedSiteModuleCategory J O))
    (HomotopyCategory.kFlat (ringedSiteModuleCategory (J.over U) (O.over U)))
    (homotopyRestriction O U) _

variable [ModuleDerived.KFlat.HomotopyTensorDescends (O := O)]
variable [ModuleDerived.KFlat.TensorDescends (O := O)]
variable [ModuleDerived.KFlat.IsLocalization (O := O)]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (O := O.over U)]
variable [ModuleDerived.KFlat.TensorDescends (O := O.over U)]
variable [ModuleDerived.KFlat.IsLocalization (O := O.over U)]

local instance sourceMonoidal : MonoidalCategory (max J O) :=
  ModuleDerived.monoidalCategory O
local instance targetMonoidal : MonoidalCategory (max (J.over U) (O.over U)) :=
  ModuleDerived.monoidalCategory (O.over U)

/-- Canonical strong-monoidal restriction for the K-flat derived tensor, obtained by
localization of the preceding explicit functor on K-flat homotopy objects. -/
@[implicit_reducible]
def restrictionDerivedMonoidal :
    (derivedRestriction O U).Monoidal := by
  letI := restrictionKFlatMonoidal O U
  let L := DerivedCategory.KFlat.localizationFunctor
    (C := ringedSiteModuleCategory J O)
  let W := HomotopyCategory.KFlat.quasiIso (C := ringedSiteModuleCategory J O)
  let G := restrictionKFlat O U ⋙ DerivedCategory.KFlat.localizationFunctor
    (C := ringedSiteModuleCategory (J.over U) (O.over U))
  let F := derivedRestriction O U
  letI : CategoryTheory.Localization.Lifting L W G F :=
    ⟨Functor.isoWhiskerLeft (HomotopyCategory.kFlat (ringedSiteModuleCategory J O)).ι
      (restriction O U).mapDerivedCategoryFactorsh⟩
  exact CategoryTheory.Localization.Monoidal.functorMonoidalOfComp L W F G

local instance sourceSymmetric : SymmetricCategory (max J O) :=
  ModuleDerived.symmetricCategory O
local instance targetSymmetric : SymmetricCategory (max (J.over U) (O.over U)) :=
  ModuleDerived.symmetricCategory (O.over U)
local instance sourceClosed : MonoidalClosed (max J O) :=
  ModuleDerived.Tensor.monoidalClosed O
local instance targetClosed : MonoidalClosed (max (J.over U) (O.over U)) :=
  ModuleDerived.Tensor.monoidalClosed (O.over U)
local instance restrictionMonoidal :
    (derivedRestriction O U).Monoidal :=
  restrictionDerivedMonoidal O U

/-- The closed comparison for the actual K-flat derived tensor and the K-injective
sheaf-valued RHom on both sites. All three structures are fixed here. -/
@[stacks 08DL "canonical derived sheaf-Hom restriction comparison",
  stacks 08JB "canonical derived sheaf-Hom restriction comparison"]
def comparison (K L : max J O) :
    (derivedRestriction O U).obj
        (ModuleDerived.InternalHom.obj K L) ⟶
      ModuleDerived.InternalHom.obj
        ((derivedRestriction O U).obj K)
        ((derivedRestriction O U).obj L) :=
  CategoryTheory.Functor.OplaxMonoidal.InternalHom.comparison (derivedRestriction O U) K L

/-- Stacks 08DL and 08JB for the fixed derived tensor and actual sheaf RHom.
This is a theorem, not an instance for arbitrary monoidal structures. Its remaining
proof obligation is to identify `comparison` with the strict-model restriction isomorphism. -/
@[stacks 08DL "canonical derived sheaf-Hom restriction isomorphism",
  stacks 08JB "canonical derived sheaf-Hom restriction isomorphism"]
theorem comparison_isIso (K L : max J O) : IsIso (comparison O U K L) := by
  sorry

end RingedSite.Hom.LocalizedRestriction.InternalHom.Canonical
