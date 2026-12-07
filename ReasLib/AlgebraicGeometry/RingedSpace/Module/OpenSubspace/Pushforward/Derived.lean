module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Tactic.CrossRefAttribute

/-!
# Unbounded derived pushforward from an open subspace

Direct image is evaluated on the specified K-injective replacement, then localized.
The adjunction maps descend the ordinary cochain adjunction and the actual augmentation.
Exact restriction supplies its native computation isomorphism. The inverse counit
uses the ordinary section-restriction inverse and the forward augmentation.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace ComplexShape
open CategoryTheory.Pretriangulated
noncomputable section
universe u
namespace AlgebraicGeometry.RingedSpace
variable {X : RingedSpace.{u}}

/-- Total right derived direct image on the actual K-injective model. -/
@[stacks 08DP "derived open-pushforward owner"]
abbrev modulePushforwardFromOpenDerived (U : Opens X.carrier) :
    moduleDerivedOnOpen X U ⥤ ModuleDerived X :=
  Functor.KInjectiveModel.derived (modulePushforwardFromOpen U)

namespace OpenSubspace.Pushforward

/-! The ordinary-to-derived comparison is owned here, next to the specified
K-injective model.  The gluing layer only consumes this map; it must not
reconstruct it from an arbitrary derived isomorphism. -/

/-- The canonical forward augmentation from the degreewise direct image to
the specified total right-derived direct image. -/
def forwardAugmentation (X : RingedSpace.{u}) (U : Opens X.carrier)
    (A : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    DerivedCategory.Q.obj
        (((modulePushforwardFromOpen U).mapHomologicalComplex (up ℤ)).obj A) ⟶
      (modulePushforwardFromOpenDerived U).obj (DerivedCategory.Q.obj A) :=
  (Functor.KInjectiveModel.unit (modulePushforwardFromOpen U)).app A

/-- The forward augmentation is natural in the open-subspace cochain. -/
theorem forwardAugmentation_naturality (X : RingedSpace.{u}) (U : Opens X.carrier)
    {A B : CochainComplex (openSubspaceModuleCategory X U) ℤ} (a : A ⟶ B) :
    DerivedCategory.Q.map
          (((modulePushforwardFromOpen U).mapHomologicalComplex (up ℤ)).map a) ≫
        forwardAugmentation X U B =
      forwardAugmentation X U A ≫
        (modulePushforwardFromOpenDerived U).map (DerivedCategory.Q.map a) := by
  exact (Functor.KInjectiveModel.unit (modulePushforwardFromOpen U)).naturality a

set_option backward.isDefEq.respectTransparency false in
/-- A K-injective input is a sufficient model condition for the forward
augmentation to compute the derived direct image. -/
theorem forwardAugmentation_isIso (X : RingedSpace.{u}) (U : Opens X.carrier)
    (A : CochainComplex (openSubspaceModuleCategory X U) ℤ) [A.IsKInjective] :
    IsIso (forwardAugmentation X U A) := by
  let R := CochainComplex.KInjectiveResolution.Construction.replacement
    (openSubspaceModuleCategory X U)
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation
    (openSubspaceModuleCategory X U)
  letI : (R.obj A).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ A
  let a : A ⟶ R.obj A := η.app A
  have hη : QuasiIso a :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ A
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff a).mp hη
  haveI : QuasiIso (((modulePushforwardFromOpen U).mapHomologicalComplex
      (up ℤ)).map a) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨(modulePushforwardFromOpen U).mapHomotopyEquiv e,
        congrArg ((modulePushforwardFromOpen U).mapHomologicalComplex _).map he⟩
  change IsIso (𝟙 _ ≫ DerivedCategory.Q.map
    (((modulePushforwardFromOpen U).mapHomologicalComplex (up ℤ)).map a) ≫ _)
  infer_instance

/-- The ordinary adjunction applied degreewise. -/
def cochainAdjunction (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (moduleRestrictionToOpen X U).mapHomologicalComplex (up ℤ) ⊣
      (modulePushforwardFromOpen U).mapHomologicalComplex (up ℤ) :=
  Adjunction.mapHomologicalComplexAdjunction (adjunction X U) (up ℤ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified inverse ordinary counit, degree by degree. -/
def cochainCounitInv (X : RingedSpace.{u}) (U : Opens X.carrier)
    (B : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    B ⟶ ((moduleRestrictionToOpen X U).mapHomologicalComplex (up ℤ)).obj
      (((modulePushforwardFromOpen U).mapHomologicalComplex (up ℤ)).obj B) where
  f n := (counitIso X U).inv.app (B.X n)
  comm' i j hij := by
    simpa using ((counitIso X U).inv.naturality (B.d i j)).symm

/-- Localize the ordinary unit, then apply the actual K-injective augmentation. -/
def derivedUnitOnCochain (X : RingedSpace.{u}) (U : Opens X.carrier)
    (A : CochainComplex X.Modules ℤ) :
    DerivedCategory.Q.obj A ⟶
      (moduleRestrictionToOpenDerived X U ⋙ modulePushforwardFromOpenDerived U).obj
        (DerivedCategory.Q.obj A) :=
  DerivedCategory.Q.map ((cochainAdjunction X U).unit.app A) ≫
    (Functor.KInjectiveModel.unit (modulePushforwardFromOpen U)).app
      ((moduleRestrictionComplexToOpen X U).obj A) ≫
    (modulePushforwardFromOpenDerived U).map
      (moduleRestrictionToOpenDerivedFactors X U A).inv

/-- Compute the model, apply the ordinary counit, and formally reverse augmentation. -/
def derivedCounitOnCochain (X : RingedSpace.{u}) (U : Opens X.carrier)
    (B : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    (modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X U).obj
      (DerivedCategory.Q.obj B) ⟶ DerivedCategory.Q.obj B :=
  (moduleRestrictionToOpenDerived X U).map
    ((Functor.KInjectiveModel.fac (modulePushforwardFromOpen U)).hom.app B) ≫
    (moduleRestrictionToOpenDerivedFactors X U
      (((modulePushforwardFromOpen U).mapHomologicalComplex (up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement
          (openSubspaceModuleCategory X U)).obj B))).hom ≫
    DerivedCategory.Q.map ((cochainAdjunction X U).counit.app
      ((CochainComplex.KInjectiveResolution.Construction.replacement
        (openSubspaceModuleCategory X U)).obj B)) ≫
    (Functor.KInjectiveModel.inputAugmentationIso B).inv

/-- Reverse the computation maps using forward augmentation and the section inverse. -/
def derivedCounitInvOnCochain (X : RingedSpace.{u}) (U : Opens X.carrier)
    (B : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    DerivedCategory.Q.obj B ⟶
      (modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X U).obj
        (DerivedCategory.Q.obj B) :=
  (Functor.KInjectiveModel.inputAugmentationIso B).hom ≫
    DerivedCategory.Q.map (cochainCounitInv X U
      ((CochainComplex.KInjectiveResolution.Construction.replacement
        (openSubspaceModuleCategory X U)).obj B)) ≫
    (moduleRestrictionToOpenDerivedFactors X U
      (((modulePushforwardFromOpen U).mapHomologicalComplex (up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement
          (openSubspaceModuleCategory X U)).obj B))).inv ≫
    (moduleRestrictionToOpenDerived X U).map
      ((Functor.KInjectiveModel.fac (modulePushforwardFromOpen U)).inv.app B)

/-- Naturality in every original cochain map. -/
theorem derivedUnitOnCochain_naturality (X : RingedSpace.{u}) (U : Opens X.carrier)
    {A B : CochainComplex X.Modules ℤ} (a : A ⟶ B) :
    DerivedCategory.Q.map a ≫ derivedUnitOnCochain X U B =
      derivedUnitOnCochain X U A ≫
        (moduleRestrictionToOpenDerived X U ⋙ modulePushforwardFromOpenDerived U).map
          (DerivedCategory.Q.map a) := sorry

/-- Naturality of the specified counit. -/
theorem derivedCounitOnCochain_naturality (X : RingedSpace.{u}) (U : Opens X.carrier)
    {A B : CochainComplex (openSubspaceModuleCategory X U) ℤ} (a : A ⟶ B) :
    (modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X U).map
        (DerivedCategory.Q.map a) ≫ derivedCounitOnCochain X U B =
      derivedCounitOnCochain X U A ≫ DerivedCategory.Q.map a := sorry

/-- Naturality of the specified reverse counit. -/
theorem derivedCounitInvOnCochain_naturality (X : RingedSpace.{u}) (U : Opens X.carrier)
    {A B : CochainComplex (openSubspaceModuleCategory X U) ℤ} (a : A ⟶ B) :
    DerivedCategory.Q.map a ≫ derivedCounitInvOnCochain X U B =
      derivedCounitInvOnCochain X U A ≫
        (modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X U).map
          (DerivedCategory.Q.map a) := sorry

/-- Unit maps before localization descent. -/
def derivedUnitOnCochains (X : RingedSpace.{u}) (U : Opens X.carrier) :
    DerivedCategory.Q ⋙ 𝟭 (ModuleDerived X) ⟶
      DerivedCategory.Q ⋙
        (moduleRestrictionToOpenDerived X U ⋙ modulePushforwardFromOpenDerived U) where
  app A := derivedUnitOnCochain X U A
  naturality := fun _ _ a ↦ derivedUnitOnCochain_naturality X U a

/-- Counit maps before localization descent. -/
def derivedCounitOnCochains (X : RingedSpace.{u}) (U : Opens X.carrier) :
    DerivedCategory.Q ⋙
        (modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X U) ⟶
      DerivedCategory.Q ⋙ 𝟭 (moduleDerivedOnOpen X U) where
  app B := derivedCounitOnCochain X U B
  naturality := fun _ _ a ↦ derivedCounitOnCochain_naturality X U a

/-- Reverse counit maps before localization descent. -/
def derivedCounitInvOnCochains (X : RingedSpace.{u}) (U : Opens X.carrier) :
    DerivedCategory.Q ⋙ 𝟭 (moduleDerivedOnOpen X U) ⟶
      DerivedCategory.Q ⋙
        (modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X U) where
  app B := derivedCounitInvOnCochain X U B
  naturality := fun _ _ a ↦ derivedCounitInvOnCochain_naturality X U a

/-- Native localization descends the supplied unit maps. -/
def restrictionDerivedUnit (X : RingedSpace.{u}) (U : Opens X.carrier) :
    𝟭 (ModuleDerived X) ⟶
      moduleRestrictionToOpenDerived X U ⋙ modulePushforwardFromOpenDerived U :=
  Localization.liftNatTrans (DerivedCategory.Q (C := X.Modules))
    (HomologicalComplex.quasiIso X.Modules (up ℤ))
    _ _ _ _ (derivedUnitOnCochains X U)

/-- Native localization descends the supplied counit maps. -/
def derivedCounit (X : RingedSpace.{u}) (U : Opens X.carrier) :
    modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X U ⟶
      𝟭 (moduleDerivedOnOpen X U) :=
  Localization.liftNatTrans (DerivedCategory.Q (C := openSubspaceModuleCategory X U))
    (HomologicalComplex.quasiIso (openSubspaceModuleCategory X U) (up ℤ))
    _ _ _ _ (derivedCounitOnCochains X U)

/-- Native localization descends the supplied reverse maps. -/
def derivedCounitInv (X : RingedSpace.{u}) (U : Opens X.carrier) :
    𝟭 (moduleDerivedOnOpen X U) ⟶
      modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X U :=
  Localization.liftNatTrans (DerivedCategory.Q (C := openSubspaceModuleCategory X U))
    (HomologicalComplex.quasiIso (openSubspaceModuleCategory X U) (up ℤ))
    _ _ _ _ (derivedCounitInvOnCochains X U)

/-- First triangle law for the specified maps. -/
theorem derived_left_triangle (X : RingedSpace.{u}) (U : Opens X.carrier) :
    Functor.whiskerRight (restrictionDerivedUnit X U) (moduleRestrictionToOpenDerived X U) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (moduleRestrictionToOpenDerived X U) (derivedCounit X U) =
      NatTrans.id (𝟭 _ ⋙ moduleRestrictionToOpenDerived X U) := sorry

/-- Second triangle law for the specified maps. -/
theorem derived_right_triangle (X : RingedSpace.{u}) (U : Opens X.carrier) :
    Functor.whiskerLeft (modulePushforwardFromOpenDerived U) (restrictionDerivedUnit X U) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (derivedCounit X U) (modulePushforwardFromOpenDerived U) =
      NatTrans.id (modulePushforwardFromOpenDerived U ⋙ 𝟭 _) := sorry

/-- The unbounded adjunction stores the displayed maps. -/
@[stacks 08DP "derived open restriction-pushforward adjunction"]
def derivedAdjunction (X : RingedSpace.{u}) (U : Opens X.carrier) :
    moduleRestrictionToOpenDerived X U ⊣ modulePushforwardFromOpenDerived U :=
  Adjunction.mkOfUnitCounit {
    unit := restrictionDerivedUnit X U
    counit := derivedCounit X U
    left_triangle := derived_left_triangle X U
    right_triangle := derived_right_triangle X U }

/-- On a localized complex the adjunction unit is the ordinary unit followed
by the specified K-injective augmentation and exact-restriction comparison. -/
@[simp]
theorem derivedAdjunction_unit_app_Q (X : RingedSpace.{u}) (U : Opens X.carrier)
    (A : CochainComplex X.Modules ℤ) :
    (derivedAdjunction X U).unit.app (DerivedCategory.Q.obj A) =
      derivedUnitOnCochain X U A := by
  simp [derivedAdjunction, restrictionDerivedUnit, Localization.liftNatTrans_app,
    derivedUnitOnCochains]

theorem derivedAdjunction_counit_app_Q (X : RingedSpace.{u}) (U : Opens X.carrier)
    (A : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    (derivedAdjunction X U).counit.app (DerivedCategory.Q.obj A) =
      derivedCounitOnCochain X U A := by
  simp [derivedAdjunction, derivedCounit, Localization.liftNatTrans_app,
    derivedCounitOnCochains]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The derived counit computes the forward augmentation on a cochain model.
This is the fixed augmentation/counit interface used by the overlap
comparison; the displayed factor is the native exact-restriction localization
comparison. -/
theorem forwardAugmentation_counit (X : RingedSpace.{u}) (U : Opens X.carrier)
    (A : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    (moduleRestrictionToOpenDerived X U).map (forwardAugmentation X U A) ≫
        (derivedAdjunction X U).counit.app (DerivedCategory.Q.obj A) =
      (moduleRestrictionToOpenDerivedFactors X U
        (((modulePushforwardFromOpen U).mapHomologicalComplex (up ℤ)).obj A)).hom ≫
      DerivedCategory.Q.map ((cochainAdjunction X U).counit.app A) := by
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation
    (openSubspaceModuleCategory X U)
  let J := (modulePushforwardFromOpen U).mapHomologicalComplex (up ℤ)
  let R := moduleRestrictionToOpenDerived X U
  have hu : forwardAugmentation X U A ≫
      (Functor.KInjectiveModel.fac (modulePushforwardFromOpen U)).hom.app A =
      DerivedCategory.Q.map (J.map (η.app A)) := by
    simp [forwardAugmentation, Functor.KInjectiveModel.unit,
      Functor.KInjectiveModel.ordinaryCochain, J, η, Category.assoc]
  rw [derivedAdjunction_counit_app_Q]
  dsimp only [derivedCounitOnCochain]
  rw [← R.map_comp_assoc, hu]
  rw [← Category.assoc (R.map _),
    OpenSubspace.Restriction.derivedFactors_naturality]
  simp only [Category.assoc]
  have hn : (moduleRestrictionComplexToOpen X U).map (J.map (η.app A)) ≫
      (cochainAdjunction X U).counit.app
        ((CochainComplex.KInjectiveResolution.Construction.replacement
          (openSubspaceModuleCategory X U)).obj A) =
      (cochainAdjunction X U).counit.app A ≫ η.app A := by
    simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_map,
      Functor.id_obj, moduleRestrictionComplexToOpen, J] using
      (cochainAdjunction X U).counit.naturality (η.app A)
  rw [← DerivedCategory.Q.map_comp_assoc, hn]
  rw [DerivedCategory.Q.map_comp]
  simp only [Category.assoc]
  change _ ≫ DerivedCategory.Q.map ((cochainAdjunction X U).counit.app A) ≫
    (Functor.KInjectiveModel.inputAugmentationIso A).hom ≫
    (Functor.KInjectiveModel.inputAugmentationIso A).inv = _
  simp only [Iso.hom_inv_id, Category.comp_id, J, Functor.id_obj]

instance derivedIsLeftAdjoint (X : RingedSpace.{u}) (U : Opens X.carrier) :
    Functor.IsLeftAdjoint (moduleRestrictionToOpenDerived X U) :=
  (derivedAdjunction X U).isLeftAdjoint

instance derivedIsRightAdjoint (X : RingedSpace.{u}) (U : Opens X.carrier) :
    Functor.IsRightAdjoint (modulePushforwardFromOpenDerived U) :=
  (derivedAdjunction X U).isRightAdjoint

/-- The displayed reverse maps undo the counit. -/
theorem derivedCounit_hom_inv_id (X : RingedSpace.{u}) (U : Opens X.carrier) :
    derivedCounit X U ≫ derivedCounitInv X U = 𝟙 _ := sorry

/-- The counit undoes the displayed reverse maps. -/
theorem derivedCounit_inv_hom_id (X : RingedSpace.{u}) (U : Opens X.carrier) :
    derivedCounitInv X U ≫ derivedCounit X U = 𝟙 _ := sorry

/-- Both maps are specified before invertibility is asserted. -/
def derivedCounitIso (X : RingedSpace.{u}) (U : Opens X.carrier) :
    modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X U ≅
      𝟭 (moduleDerivedOnOpen X U) where
  hom := derivedCounit X U
  inv := derivedCounitInv X U
  hom_inv_id := derivedCounit_hom_inv_id X U
  inv_hom_id := derivedCounit_inv_hom_id X U

instance derivedCounitIsIso (X : RingedSpace.{u}) (U : Opens X.carrier) :
    IsIso (derivedAdjunction X U).counit := (derivedCounitIso X U).isIso_hom

@[stacks 08DP "derived open restriction-pushforward counit component"]
instance derivedCounitAppIsIso (X : RingedSpace.{u}) (U : Opens X.carrier)
    (F : moduleDerivedOnOpen X U) :
    IsIso ((derivedAdjunction X U).counit.app F) :=
  (derivedCounitIso X U).app F |>.isIso_hom

/-- Native fully faithful data use the constructed counit isomorphism. -/
@[stacks 08DP "derived open pushforward is fully faithful"]
def derivedFullyFaithful (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (modulePushforwardFromOpenDerived U).FullyFaithful :=
  (derivedAdjunction X U).fullyFaithfulROfIsIsoCounit

instance derivedFull (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (modulePushforwardFromOpenDerived U).Full := (derivedFullyFaithful X U).full

instance derivedFaithful (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (modulePushforwardFromOpenDerived U).Faithful := (derivedFullyFaithful X U).faithful

/-- Native uniqueness compares the specified K-injective open direct image with the
ambient total right derived direct image of the same open immersion. Both functors
are compared with the actual cochain augmentation; no isomorphism is supplied as input. -/
def derivedPushforwardIso (X : RingedSpace.{u}) (U : Opens X.carrier) :
    modulePushforwardFromOpenDerived U ≅
      moduleDerivedPushforward (X.ofRestrict U.isOpenEmbedding) := by
  letI hNative : (moduleDerivedPushforward (X.ofRestrict U.isOpenEmbedding)).IsRightDerivedFunctor
      (moduleDerivedPushforward.unit (X.ofRestrict U.isOpenEmbedding))
      (HomologicalComplex.quasiIso (openSubspaceModuleCategory X U) (up ℤ)) :=
    Functor.RightDerived.KInjective.isRightDerived (modulePushforwardFromOpen U)
  exact @Functor.KInjectiveModel.isoOfModel
    (openSubspaceModuleCategory X U) _ _ _ X.Modules _ _ _ _
    (modulePushforwardFromOpen U) _
    (moduleDerivedPushforward (X.ofRestrict U.isOpenEmbedding))
    (moduleDerivedPushforward.unit (X.ofRestrict U.isOpenEmbedding)) hNative

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two specified open-immersion models preserve the actual adjunction
unit: exact restriction is compared with total pullback, and the K-injective
open direct image with public total direct image. -/
theorem derivedAdjunction_unit_compatibility (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (derivedAdjunction X U).unit ≫
        Functor.whiskerLeft (moduleRestrictionToOpenDerived X U)
          (derivedPushforwardIso X U).hom ≫
        Functor.whiskerRight (OpenSubspace.Restriction.derivedPullbackComparison X U)
          (moduleDerivedPushforward (X.ofRestrict U.isOpenEmbedding)) =
      (moduleDerivedAdjunction (X.ofRestrict U.isOpenEmbedding)).unit := by
  let j := X.ofRestrict U.isOpenEmbedding
  letI : Limits.PreservesFiniteLimits (RingedSpace.Hom.pullback j) :=
    OpenSubspace.Restriction.preservesFiniteLimits X U
  letI : Limits.PreservesFiniteColimits (RingedSpace.Hom.pullback j) :=
    OpenSubspace.Restriction.preservesFiniteColimits X U
  let F := moduleRestrictionComplexToOpen X U
  let R := moduleDerivedPushforward j
  let θ := modulePullbackDerivedExactIso j
  have hθ : OpenSubspace.Restriction.derivedPullbackComparison X U = θ.hom := rfl
  rw [hθ]
  apply Localization.natTrans_ext (DerivedCategory.Q (C := X.Modules))
    (HomologicalComplex.quasiIso X.Modules (up ℤ))
  intro A
  change (derivedAdjunction X U).unit.app (DerivedCategory.Q.obj A) ≫
      (derivedPushforwardIso X U).hom.app
        ((moduleRestrictionToOpenDerived X U).obj (DerivedCategory.Q.obj A)) ≫
      R.map (θ.hom.app (DerivedCategory.Q.obj A)) =
    (DerivedAdjunction.unit j).app (DerivedCategory.Q.obj A)
  let δ := (DerivedAdjunction.pullbackComputationIso j A).hom ≫
    DerivedCategory.Q.map (F.map (SheafOfModules.CellReplacement.augmentation A))
  have hδ : θ.hom.app (DerivedCategory.Q.obj A) ≫ δ =
      (moduleRestrictionToOpenDerivedFactors X U A).hom :=
    DerivedAdjunction.pullbackExactIso_computation j A
  have hδ' : δ = θ.inv.app (DerivedCategory.Q.obj A) ≫
      (moduleRestrictionToOpenDerivedFactors X U A).hom := by
    apply (cancel_epi (θ.hom.app (DerivedCategory.Q.obj A))).mp
    simpa only [← Category.assoc, θ.hom_inv_id_app, Category.id_comp] using hδ
  haveI : IsIso δ := by rw [hδ']; infer_instance
  apply (cancel_mono (R.map δ)).mp
  simp only [Category.assoc]
  rw [← R.map_comp, hδ,
    derivedAdjunction_unit_app_Q, DerivedAdjunction.unit_app_Q]
  rw [DerivedAdjunction.unitOnCochain_augmentation]
  dsimp only [derivedUnitOnCochain]
  simp only [Category.assoc]
  rw [← Category.assoc
    ((modulePushforwardFromOpenDerived U).map
      (moduleRestrictionToOpenDerivedFactors X U A).inv),
    (derivedPushforwardIso X U).hom.naturality]
  simp only [Category.assoc]
  rw [← R.map_comp, Iso.inv_hom_id, R.map_id, Category.comp_id]
  change DerivedCategory.Q.map ((cochainAdjunction X U).unit.app A) ≫
      ((Functor.KInjectiveModel.unit (modulePushforwardFromOpen U)).app (F.obj A) ≫
        (derivedPushforwardIso X U).hom.app (DerivedCategory.Q.obj (F.obj A))) = _
  rw [show (derivedPushforwardIso X U).hom =
      (DerivedAdjunction.pushforwardModelIso j).hom from rfl,
    DerivedAdjunction.pushforwardModelIso_unit_app]
  rfl

/-- The actual adjunction unit becomes invertible after restriction. The triangle
identity identifies its restriction with the inverse of the constructed counit. -/
theorem restriction_unit_isIso (X : RingedSpace.{u}) (U : Opens X.carrier)
    (E : ModuleDerived X) :
    IsIso ((moduleRestrictionToOpenDerived X U).map
      ((derivedAdjunction X U).unit.app E)) := by
  exact isIso_of_comp_hom_eq_id
    ((derivedAdjunction X U).counit.app ((moduleRestrictionToOpenDerived X U).obj E))
    ((derivedAdjunction X U).left_triangle_components E)

/-- Every distinguished completion of the actual unit has third vertex zero
after restriction. This holds on arbitrary ringed spaces, including the empty open. -/
theorem unitTriangle_restrict_isZero (X : RingedSpace.{u}) (U : Opens X.carrier)
    (E N : ModuleDerived X)
    (b : (modulePushforwardFromOpenDerived U).obj
      ((moduleRestrictionToOpenDerived X U).obj E) ⟶ N)
    (c : N ⟶ E⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((derivedAdjunction X U).unit.app E) b c ∈
      distTriang (ModuleDerived X)) :
    Limits.IsZero ((moduleRestrictionToOpenDerived X U).obj N) := by
  let R := moduleRestrictionToOpenDerived X U
  exact Triangle.isZero₃_of_isIso₁
    (R.mapTriangle.obj (Triangle.mk ((derivedAdjunction X U).unit.app E) b c))
    (R.map_distinguished _ hT) (restriction_unit_isIso X U E)

end OpenSubspace.Pushforward
end AlgebraicGeometry.RingedSpace
