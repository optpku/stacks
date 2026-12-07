module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.DerivedBaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.LeftDerived.Composition
public import ReasLib.Algebra.Category.ModuleCat.CellReplacement
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Derivability of affine-base module functors

Associated modules and global sections over an affine base have their canonical unbounded
derived functors.
-/

@[expose] public section

open CategoryTheory
attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Associated-module formation over an affine base has its total left derived functor. -/
instance affineBaseModuleAssociatedFunctor_hasLeftDerived
    (A : Type u) [CommRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of A)) :
    AffineBaseModuleDerivedAdjunction.HasLeftDerived A p :=
  Functor.ModuleCatCellModel.hasLeftDerivedFunctor (affineBaseModuleAssociatedFunctor A p)

/-- Global sections over an affine base have their total right derived functor. -/
instance affineBaseModuleGlobalSectionsFunctor_hasRightDerived
    (A : Type u) [CommRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of A)) :
    AffineBaseModuleDerivedAdjunction.HasRightDerived A p := by
  letI : IsGrothendieckAbelian.{u} X.Modules :=
    inferInstanceAs (IsGrothendieckAbelian.{u} (SheafOfModules.{u} X.ringCatSheaf))
  exact Functor.KInjectiveModel.Homotopy.hasRightDerived
    (affineBaseModuleGlobalSectionsFunctor A p)

/-- The actual module-cell and K-injective models supply both mixed-derived universal
properties used by the canonical affine derived adjunction. No properness or Noetherian
hypothesis is needed for these absolute-derived laws. -/
instance affineBaseModuleDerivedAdjunction_hasPair
    (A : Type u) [CommRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of A))
    [AffineBaseModuleDerivedAdjunction.HasLeftDerived A p]
    [AffineBaseModuleDerivedAdjunction.HasRightDerived A p] :
    AffineBaseModuleDerivedAdjunction.HasPair A p := by
  letI : IsGrothendieckAbelian.{u} X.Modules :=
    inferInstanceAs (IsGrothendieckAbelian.{u} (SheafOfModules.{u} X.ringCatSheaf))
  exact
    { toIsLeftDerivedFunctor := Functor.ModuleCatCellModel.postcompose
        (affineBaseModuleAssociatedFunctor A p)
        (affineBaseModuleDerivedGlobalSectionsFunctor A p)
      toIsRightDerivedFunctor := Functor.KInjectiveModel.Homotopy.postcompose
        (affineBaseModuleGlobalSectionsFunctor A p)
        (affineBaseModuleDerivedGlobalSectionsFunctor A p)
        (Functor.RightDerived.Homotopy.unit (affineBaseModuleGlobalSectionsFunctor A p))
        (affineBaseModuleDerivedAssociatedFunctor A p) }

/-- Pullback along an affine base-change projection uses the existing sheaf-cell derived
pullback owner. -/
instance affineBaseChangeModulePullback_hasLeftDerived
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A)) :
    AffineBaseChangeDerivedCompatibility.HasPullback A A' p :=
  RingedSpace.modulePullbackToDerived_hasLeftDerivedFunctor
    (Scheme.AffineBaseChange.toSource A A' p).toShHom

namespace AffineBaseChangeDerivedCompatibility

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Scheme.Modules.schemeModulesHasDerivedCategory

noncomputable instance targetPullbackAdditive
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A)) :
    (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive := by
  constructor
  intro M N f g
  simp

noncomputable abbrev targetCompositeFunctor
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A)) :=
  affineBaseModuleAssociatedFunctor A p ⋙
    Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)

theorem targetPullbackCochainInverts
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive] :
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)).IsInvertedBy
      (@Functor.CellModel.cochain _ _ _ _ _ _ _ _ _ _
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)) hadd) := by
  exact RingedSpace.ModulePullbackCells.cochain_inverts
    (Scheme.AffineBaseChange.toSource A A' p).toShHom

/- The source model after scalar extension is K-projective.  The proof is supplied by the
  module-cell owner in the follow-up model task; this named proposition keeps the required
  hypothesis explicit in the source-model API. -/
theorem extendedCell_isKProjective
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    (K : CochainComplex (ModuleCat A) ℤ) :
    CochainComplex.IsKProjective
      (((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (ModuleCat.CellReplacement.replacement K)) := by
  letI := ModuleCat.CellReplacement.replacement_isKProjective K
  apply CochainComplex.IsKProjective.map_of_adjunction
    (ModuleCat.extendScalars (algebraMap A A'))
    (ModuleCat.restrictScalars (algebraMap A A'))
    (ModuleCat.extendRestrictScalarsAdj (algebraMap A A'))
  intro M hM n
  exact ModuleCat.restrictScalars_map_exact (algebraMap A A') (M.sc n) (hM n)

/- The specified second module-cell augmentation is sent to a quasi-isomorphism by the affine
  associated-module functor. -/
theorem sourceModelAugmentation_quasiIso
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    (K : CochainComplex (ModuleCat A) ℤ) :
    QuasiIso (((affineBaseModuleAssociatedFunctor A'
      (Scheme.AffineBaseChange.toBase A A' p)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
      (ModuleCat.CellReplacement.augmentation
        (((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (ModuleCat.CellReplacement.replacement K)))) := by
  let C := ((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (ModuleCat.CellReplacement.replacement K)
  let G := affineBaseModuleAssociatedFunctor A'
    (Scheme.AffineBaseChange.toBase A A' p)
  letI : CochainComplex.IsKProjective C := extendedCell_isKProjective A A' K
  letI := ModuleCat.CellReplacement.replacement_isKProjective C
  have ht := (CochainComplex.IsKProjective.quasiIso_iff
    (ModuleCat.CellReplacement.augmentation C)).mp
      (ModuleCat.CellReplacement.augmentation_quasiIso C)
  obtain ⟨e, he⟩ := ht
  apply homotopyEquivalences_le_quasiIso _ _ _
  exact ⟨G.mapHomotopyEquiv e,
    congrArg (G.mapHomologicalComplex (ComplexShape.up ℤ)).map he⟩

/- The concrete module-cell computation comparison.  Its inverse is built by the native
  localization comparison for the displayed augmentation and by the canonical total-derived
  uniqueness isomorphisms. -/
noncomputable def sourceCellCompositionIso
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A)) :
    ModuleCat.derivedExtensionOfScalars (algebraMap A A') ⋙
        affineBaseModuleDerivedAssociatedFunctor A'
          (Scheme.AffineBaseChange.toBase A A' p) ≅
      Functor.ModuleCatCellModel.derived
        (ModuleCat.extendScalars (algebraMap A A') ⋙
          affineBaseModuleAssociatedFunctor A'
            (Scheme.AffineBaseChange.toBase A A' p)) :=
  Functor.isoWhiskerRight
      (Functor.ModuleCatCellModel.totalLeftDerivedIso
        (ModuleCat.extendScalars (algebraMap A A'))).symm _ ≪≫
    Functor.isoWhiskerLeft _
      (Functor.ModuleCatCellModel.totalLeftDerivedIso
        (affineBaseModuleAssociatedFunctor A'
          (Scheme.AffineBaseChange.toBase A A' p))).symm ≪≫
    Functor.ModuleCatCellModel.compositionIso
      (ModuleCat.extendScalars (algebraMap A A'))
      (affineBaseModuleAssociatedFunctor A'
        (Scheme.AffineBaseChange.toBase A A' p))
      (ModuleCat.extendScalars (algebraMap A A') ⋙
        affineBaseModuleAssociatedFunctor A'
          (Scheme.AffineBaseChange.toBase A A' p))
      (Iso.refl _) (sourceModelAugmentation_quasiIso A A' p)

/- The iterated scalar-extension route has the specified Composition counit universal property.
  This is transported from the actual module-cell witness by the preceding counit equation. -/
instance sourceRoute
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [AffineBaseChangeDerivedCompatibility.HasScalarExtension A A']
    [AffineBaseModuleDerivedAdjunction.HasLeftDerived A'
      (Scheme.AffineBaseChange.toBase A A' p)] :
    AffineBaseChangeDerivedCompatibility.SourceRoute A A' p := by
  let F := affineBaseModuleAssociatedFunctor A'
    (Scheme.AffineBaseChange.toBase A A' p)
  let G := ModuleCat.extendScalars (algebraMap A A')
  let H := G ⋙ F
  let e := sourceCellCompositionIso A A' p
  let hAcyclic := sourceModelAugmentation_quasiIso A A' p
  dsimp only [AffineBaseChangeDerivedCompatibility.SourceRoute]
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension]
  rw [Functor.isRightKanExtension_iff_of_iso₂
    (Functor.LeftDerived.Homotopy.Composition.counit F G)
    (Functor.LeftDerived.Homotopy.Composition.counit F G ≫
      (Functor.LeftDerived.Homotopy.Composition.toDerivedIso F G H (Iso.refl _)).inv)
    (Functor.LeftDerived.Homotopy.Composition.toDerivedIso F G H (Iso.refl _)).symm
    (Iso.refl _)
    (by simp)]
  rw [← Functor.isLeftDerivedFunctor_iff_isRightKanExtension
    (ModuleCat.derivedExtensionOfScalars (algebraMap A A') ⋙
      affineBaseModuleDerivedAssociatedFunctor A'
        (Scheme.AffineBaseChange.toBase A A' p))
    (Functor.LeftDerived.Homotopy.Composition.counit F G ≫
      (Functor.LeftDerived.Homotopy.Composition.toDerivedIso F G H (Iso.refl _)).inv)
    (HomotopyCategory.quasiIso (ModuleCat A) (ComplexShape.up ℤ))]
  apply (Functor.isLeftDerivedFunctor_iff_of_iso
    (LF := ModuleCat.derivedExtensionOfScalars (algebraMap A A') ⋙
      affineBaseModuleDerivedAssociatedFunctor A'
        (Scheme.AffineBaseChange.toBase A A' p))
    (LF' := Functor.ModuleCatCellModel.derived H)
    (α := Functor.LeftDerived.Homotopy.Composition.counit F G ≫
      (Functor.LeftDerived.Homotopy.Composition.toDerivedIso F G H (Iso.refl _)).inv)
    (α' := Functor.ModuleCatCellModel.homotopyCounit H)
    (HomotopyCategory.quasiIso (ModuleCat A) (ComplexShape.up ℤ)) e ?_).mpr
      (Functor.ModuleCatCellModel.isLeftDerived H)
  simpa [sourceCellCompositionIso, e] using
    (Functor.ModuleCatCellModel.compositionIso_counit G F H (Iso.refl _) hAcyclic)

noncomputable def targetAssociatedCell
    (A : Type u) [CommRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of A))
    (K : CochainComplex (ModuleCat A) ℤ) : CochainComplex X.Modules ℤ :=
  SheafOfModules.CellReplacement.model
    (((affineBaseModuleAssociatedFunctor A p).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (ModuleCat.CellReplacement.replacement K))

theorem targetAssociatedCell_isKFlat
    (A : Type u) [CommRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of A))
    (K : CochainComplex (ModuleCat A) ℤ) :
    (targetAssociatedCell A p K).IsKFlat := by
  dsimp [targetAssociatedCell]
  exact SheafOfModules.RingedSite.CellReplacement.model_isKFlat
    (J := Opens.grothendieckTopology X) (O := X.sheaf) _

theorem targetAssociatedCell_termwiseFlat
    (A : Type u) [CommRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of A))
    (K : CochainComplex (ModuleCat A) ℤ) :
    HomologicalComplex.IsTermwiseFlat (targetAssociatedCell A p K) := by
  dsimp [targetAssociatedCell]
  exact SheafOfModules.RingedSite.CellReplacement.model_termwiseFlat
    (J := Opens.grothendieckTopology X) (O := X.sheaf) _

noncomputable def targetAugmentation
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive]
    (K : CochainComplex (ModuleCat A) ℤ) :
    (((Scheme.Modules.pullback
      (Scheme.AffineBaseChange.toSource A A' p)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (SheafOfModules.CellReplacement.model
        (((affineBaseModuleAssociatedFunctor A p).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (ModuleCat.CellReplacement.replacement K)))) ⟶
      (((Scheme.Modules.pullback
      (Scheme.AffineBaseChange.toSource A A' p)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((affineBaseModuleAssociatedFunctor A p).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (ModuleCat.CellReplacement.replacement K))) :=
  ((Scheme.Modules.pullback
      (Scheme.AffineBaseChange.toSource A A' p)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
      (SheafOfModules.CellReplacement.augmentation
        (((affineBaseModuleAssociatedFunctor A p).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (ModuleCat.CellReplacement.replacement K)))

theorem targetModelAugmentation_quasiIso
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    (K : CochainComplex (ModuleCat A) ℤ) :
    QuasiIso (targetAugmentation A A' p K) := by
  sorry

noncomputable def targetCellModelDerived
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive]
    (hG : (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)).IsInvertedBy
      (@Functor.CellModel.cochain _ _ _ _ _ _ _ _ _ _
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)) hadd)) :
    DerivedCategory X.Modules ⥤
      DerivedCategory (Scheme.AffineBaseChange.baseChange A A' p).Modules :=
  by
    exact @Functor.CellModel.derived _ _ _ _ _ _ _ _ _ _ _
      (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
      hadd hG

noncomputable def targetCellModelFac
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive]
    (hG : (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)).IsInvertedBy
      (@Functor.CellModel.cochain _ _ _ _ _ _ _ _ _ _
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)) hadd)) :
    (DerivedCategory.Q ⋙ targetCellModelDerived A A' p hG) ≅
      @Functor.CellModel.cochain _ _ _ _ _ _ _ _ _ _
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
        (targetPullbackAdditive A A' p) :=
  by
    exact @Functor.CellModel.fac _ _ _ _ _ _ _ _ _ _ _
      (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
      hadd hG

noncomputable def targetCellCompositionOnInput
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive]
    (K : CochainComplex (ModuleCat A) ℤ) :
    (Functor.ModuleCatCellModel.derived (affineBaseModuleAssociatedFunctor A p) ⋙
      targetCellModelDerived A A' p
        (targetPullbackCochainInverts A A' p (hadd := hadd))).obj
        (DerivedCategory.Q.obj K) ≅
    (Functor.ModuleCatCellModel.derived (targetCompositeFunctor A A' p)).obj
        (DerivedCategory.Q.obj K) :=
  (targetCellModelDerived A A' p
      (targetPullbackCochainInverts A A' p (hadd := hadd))).mapIso
      ((Functor.ModuleCatCellModel.fac (affineBaseModuleAssociatedFunctor A p)).app K) ≪≫
    (targetCellModelFac A A' p
      (targetPullbackCochainInverts A A' p (hadd := hadd))).app
      (((affineBaseModuleAssociatedFunctor A p).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (ModuleCat.CellReplacement.replacement K)) ≪≫
    Localization.isoOfHom
      (DerivedCategory.Q (C := (Scheme.AffineBaseChange.baseChange A A' p).Modules))
      (HomologicalComplex.quasiIso
        (Scheme.AffineBaseChange.baseChange A A' p).Modules (ComplexShape.up ℤ))
      (targetAugmentation A A' p K)
      (targetModelAugmentation_quasiIso A A' p K) ≪≫
    ((Functor.ModuleCatCellModel.fac (targetCompositeFunctor A A' p)).app K).symm

noncomputable abbrev targetCompositeQFunctor
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive] :
    CochainComplex (ModuleCat A) ℤ ⥤
      DerivedCategory (Scheme.AffineBaseChange.baseChange A A' p).Modules :=
  (DerivedCategory.Q (C := ModuleCat A)) ⋙
    Functor.ModuleCatCellModel.derived (targetCompositeFunctor A A' p)

noncomputable abbrev targetMixedQFunctor
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive] :
    CochainComplex (ModuleCat A) ℤ ⥤
      DerivedCategory (Scheme.AffineBaseChange.baseChange A A' p).Modules :=
  (DerivedCategory.Q (C := ModuleCat A)) ⋙ Functor.ModuleCatCellModel.derived
    (affineBaseModuleAssociatedFunctor A p) ⋙ targetCellModelDerived A A' p
      (targetPullbackCochainInverts A A' p (hadd := hadd))

/-- The specified second augmentation, natural in the original module complex. -/
noncomputable def targetAugmentationNatTrans
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive] :=
  Functor.whiskerLeft
    (ModuleCat.CellReplacement.functor A ⋙
      (affineBaseModuleAssociatedFunctor A p).mapHomologicalComplex (ComplexShape.up ℤ))
    (Functor.whiskerRight SheafOfModules.CellReplacement.augmentationNatTrans
      (@Functor.CellModel.ordinaryCochain _ _ _ _ _ _ _ _
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)) hadd))

set_option backward.isDefEq.respectTransparency false in
theorem targetCellCompositionOnInput_naturality
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive]
    {K L : CochainComplex (ModuleCat A) ℤ} (f : K ⟶ L) :
    (targetMixedQFunctor A A' p).map f ≫
      (targetCellCompositionOnInput A A' p L).hom =
    (targetCellCompositionOnInput A A' p K).hom ≫
      (targetCompositeQFunctor A A' p).map f := by
  let F := affineBaseModuleAssociatedFunctor A p
  let G := Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)
  let LG := targetCellModelDerived A A' p
    (targetPullbackCochainInverts A A' p (hadd := hadd))
  let α := Functor.whiskerRight (Functor.ModuleCatCellModel.fac F).hom LG ≫
    Functor.whiskerLeft (ModuleCat.CellReplacement.functor A ⋙
      F.mapHomologicalComplex (ComplexShape.up ℤ))
      (targetCellModelFac A A' p
        (targetPullbackCochainInverts A A' p (hadd := hadd))).hom ≫
    targetAugmentationNatTrans A A' p ≫
    (Functor.ModuleCatCellModel.fac (targetCompositeFunctor A A' p)).inv
  simpa only [α, F, G, LG, targetMixedQFunctor, targetCompositeQFunctor,
    targetCellCompositionOnInput, targetAugmentationNatTrans, targetAugmentation,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Localization.isoOfHom_hom, Functor.leftUnitor_hom_app, Category.comp_id,
    Functor.CellModel.ordinaryCochain, Functor.comp_map, Functor.comp_obj,
    Functor.id_obj, Functor.comp, ModuleCat.CellReplacement.functor,
    SheafOfModules.CellReplacement.augmentationNatTrans,
    Category.id_comp, Category.assoc] using α.naturality f

noncomputable def targetCellCompositionOnCochains
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive] :
    DerivedCategory.Q ⋙ Functor.ModuleCatCellModel.derived
        (affineBaseModuleAssociatedFunctor A p) ⋙
        targetCellModelDerived A A' p
          (targetPullbackCochainInverts A A' p (hadd := hadd)) ≅
      DerivedCategory.Q ⋙ Functor.ModuleCatCellModel.derived
        (targetCompositeFunctor A A' p) :=
  NatIso.ofComponents (targetCellCompositionOnInput A A' p)
    (targetCellCompositionOnInput_naturality A A' p)

noncomputable def targetCellCompositionIso
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive] :
    Functor.ModuleCatCellModel.derived (affineBaseModuleAssociatedFunctor A p) ⋙
        targetCellModelDerived A A' p
          (targetPullbackCochainInverts A A' p (hadd := hadd)) ≅
      Functor.ModuleCatCellModel.derived (targetCompositeFunctor A A' p) :=
  Localization.liftNatIso
    (DerivedCategory.Q (C := ModuleCat A))
    (HomologicalComplex.quasiIso (ModuleCat A) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ Functor.ModuleCatCellModel.derived
      (affineBaseModuleAssociatedFunctor A p) ⋙
      targetCellModelDerived A A' p
        (targetPullbackCochainInverts A A' p (hadd := hadd)))
    (DerivedCategory.Q ⋙ Functor.ModuleCatCellModel.derived
      (targetCompositeFunctor A A' p))
    (Functor.ModuleCatCellModel.derived (affineBaseModuleAssociatedFunctor A p) ⋙
      targetCellModelDerived A A' p
        (targetPullbackCochainInverts A A' p (hadd := hadd)))
    (Functor.ModuleCatCellModel.derived (targetCompositeFunctor A A' p))
    (targetCellCompositionOnCochains A A' p)


noncomputable abbrev targetPullbackOrdinaryCochain
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive] :
    CochainComplex X.Modules ℤ ⥤
      DerivedCategory (Scheme.AffineBaseChange.baseChange A A' p).Modules :=
  @Functor.CellModel.ordinaryCochain _ _ _ _ _ _ _ _
    (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)) hadd

theorem targetPullbackModelAugmentation_isIso
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive]
    (K : CochainComplex X.Modules ℤ) :
    IsIso ((targetPullbackOrdinaryCochain A A' p).map
      (SheafOfModules.CellReplacement.augmentation
        (SheafOfModules.CellReplacement.model K))) := by
  exact RingedSpace.ModulePullbackCells.modelAugmentation_isIso
    (Scheme.AffineBaseChange.toSource A A' p).toShHom K


set_option backward.isDefEq.respectTransparency false in
/-- The mixed cell comparison preserves the specified cochain counits. -/
theorem targetCellCompositionIso_cochainCounit_app
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive]
    (K : CochainComplex (ModuleCat A) ℤ) :
    (targetCellCompositionIso A A' p).hom.app (DerivedCategory.Q.obj K) ≫
        (Functor.ModuleCatCellModel.counit (targetCompositeFunctor A A' p)).app K =
      (targetCellModelDerived A A' p (targetPullbackCochainInverts A A' p)).map
        ((Functor.ModuleCatCellModel.counit (affineBaseModuleAssociatedFunctor A p)).app K) ≫
      (Functor.CellModel.counit
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
        (targetPullbackCochainInverts A A' p)).app
          (((affineBaseModuleAssociatedFunctor A p).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) := by
  let F := affineBaseModuleAssociatedFunctor A p
  let G := Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)
  let hG := targetPullbackCochainInverts A A' p
  let LG := targetCellModelDerived A A' p hG
  let f := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (ModuleCat.CellReplacement.augmentation K)
  calc
    _ = LG.map ((Functor.ModuleCatCellModel.fac F).hom.app K) ≫
        (Functor.CellModel.counit G hG).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (ModuleCat.CellReplacement.replacement K)) ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
      simp only [targetCellCompositionIso, targetCellCompositionOnCochains,
        Localization.liftNatIso_hom, Localization.liftNatTrans_app,
        Localization.Lifting.compLeft_iso, Iso.refl_hom, NatTrans.id_app,
        NatIso.ofComponents_hom_app, targetCellCompositionOnInput, Iso.trans_hom,
        Functor.mapIso_hom, Iso.app_hom, Localization.isoOfHom_hom, Iso.symm_hom,
        Iso.app_inv, Iso.refl_inv, Category.comp_id, Category.id_comp,
        Functor.ModuleCatCellModel.counit, Functor.CellModel.counit,
        ModuleCat.CellReplacement.augmentationNatTrans, NatTrans.comp_app,
        Functor.whiskerRight_app, Functor.id_obj, Functor.comp_map,
        Functor.leftUnitor_hom_app, Category.assoc, Iso.inv_hom_id_app_assoc,
        targetCellModelFac, targetCellModelDerived, targetAugmentation,
        Functor.CellModel.ordinaryCochain, Functor.ModuleCatCellModel.ordinaryCochain,
        SheafOfModules.CellReplacement.augmentationNatTrans, F, G, hG, LG, f,
        targetCompositeFunctor]
      erw [Category.comp_id]
    _ = LG.map ((Functor.ModuleCatCellModel.fac F).hom.app K) ≫
        LG.map (DerivedCategory.Q.map f) ≫
        (Functor.CellModel.counit G hG).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
      simpa only [LG, targetCellModelDerived, G, Functor.CellModel.ordinaryCochain,
        Functor.comp_map, Category.assoc] using
        congrArg (fun t => LG.map ((Functor.ModuleCatCellModel.fac F).hom.app K) ≫ t)
          ((Functor.CellModel.counit G hG).naturality f).symm
    _ = _ := by
      simp only [Functor.ModuleCatCellModel.ordinaryCochain,
        Functor.ModuleCatCellModel.counit, ModuleCat.CellReplacement.augmentationNatTrans,
        NatTrans.comp_app, Functor.whiskerRight_app, Functor.id_obj, Functor.comp_map,
        Functor.leftUnitor_hom_app, Category.assoc, Functor.map_comp, f, F, LG]
      erw [(targetCellModelDerived A A' p hG).map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The mixed cell comparison preserves the specified homotopy counits. -/
theorem targetCellCompositionIso_homotopyCounit_app
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive]
    (K : HomotopyCategory (ModuleCat A) (ComplexShape.up ℤ)) :
    (targetCellCompositionIso A A' p).hom.app (DerivedCategory.Qh.obj K) ≫
        (Functor.ModuleCatCellModel.homotopyCounit (targetCompositeFunctor A A' p)).app K =
      (targetCellModelDerived A A' p (targetPullbackCochainInverts A A' p)).map
        ((Functor.ModuleCatCellModel.homotopyCounit
          (affineBaseModuleAssociatedFunctor A p)).app K) ≫
      (Functor.CellModel.homotopyCounit
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
        (targetPullbackCochainInverts A A' p)).app
          (((affineBaseModuleAssociatedFunctor A p).mapHomotopyCategory
            (ComplexShape.up ℤ)).obj K) ≫
      (Functor.LeftDerived.Homotopy.Composition.toDerivedIso
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
        (affineBaseModuleAssociatedFunctor A p) (targetCompositeFunctor A A' p)
        (Iso.refl _)).inv.app K := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  let F := affineBaseModuleAssociatedFunctor A p
  let G := Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)
  let H := targetCompositeFunctor A A' p
  let hG := targetPullbackCochainInverts A A' p
  change (targetCellCompositionIso A A' p).hom.app (DerivedCategory.Q.obj K) ≫
    (Functor.ModuleCatCellModel.homotopyCounit H).app
      ((HomotopyCategory.quotient _ _).obj K) =
    (targetCellModelDerived A A' p hG).map
      ((Functor.ModuleCatCellModel.homotopyCounit F).app
        ((HomotopyCategory.quotient _ _).obj K)) ≫
    (Functor.CellModel.homotopyCounit G hG).app
      ((HomotopyCategory.quotient _ _).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
    (Functor.LeftDerived.Homotopy.Composition.toDerivedIso G F H (Iso.refl _)).inv.app
      ((HomotopyCategory.quotient _ _).obj K)
  rw [Functor.ModuleCatCellModel.homotopyCounit_app_quotient,
    Functor.ModuleCatCellModel.homotopyCounit_app_quotient,
    Functor.CellModel.homotopyCounit_app_quotient]
  have ht :
      (Functor.LeftDerived.Homotopy.Composition.toDerivedIso G F H (Iso.refl _)).inv.app
        ((HomotopyCategory.quotient _ _).obj K) =
      DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl H) (ComplexShape.up ℤ)).hom.app K) := by
    change 𝟙 _ ≫ (DerivedCategory.Q
      (C := (Scheme.AffineBaseChange.baseChange A A' p).Modules)).map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl H) (ComplexShape.up ℤ)).hom.app K) = _
    exact Category.id_comp _
  have hc : (Functor.mapHomologicalComplexCompIso (Iso.refl H)
      (ComplexShape.up ℤ)).hom.app K = 𝟙 _ := by
    ext i
    rfl
  rw [ht, hc, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  exact targetCellCompositionIso_cochainCounit_app A A' p K

set_option backward.isDefEq.respectTransparency false in
/-- Native uniqueness identifies the sheaf-cell pullback with the public total derived one. -/
noncomputable def targetPullbackCellIso
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive] :
    targetCellModelDerived A A' p (targetPullbackCochainInverts A A' p) ≅
      Functor.LeftDerived.Homotopy.functor
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)) :=
  RingedSpace.modulePullbackDerivedCellIso
    (Scheme.AffineBaseChange.toSource A A' p).toShHom

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the mixed comparison respects the canonical iterated counit. -/
theorem targetCellCompositionIso_counit
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
    [hadd : (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)).Additive] :
    Functor.whiskerLeft (DerivedCategory.Qh (C := ModuleCat A))
      ((Functor.isoWhiskerRight
          (Functor.ModuleCatCellModel.totalLeftDerivedIso
            (affineBaseModuleAssociatedFunctor A p)).symm
          (Functor.LeftDerived.Homotopy.functor
            (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))) ≪≫
        Functor.isoWhiskerLeft _ (targetPullbackCellIso A A' p).symm ≪≫
        targetCellCompositionIso A A' p).hom) ≫
      Functor.ModuleCatCellModel.homotopyCounit (targetCompositeFunctor A A' p) =
    Functor.LeftDerived.Homotopy.Composition.counit
      (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
      (affineBaseModuleAssociatedFunctor A p) ≫
      (Functor.LeftDerived.Homotopy.Composition.toDerivedIso
        (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
        (affineBaseModuleAssociatedFunctor A p) (targetCompositeFunctor A A' p)
        (Iso.refl _)).inv := by
  ext K
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.assoc]
  rw [targetCellCompositionIso_homotopyCounit_app A A' p]
  erw [← reassoc_of% ((targetPullbackCellIso A A' p).inv.naturality
    ((Functor.ModuleCatCellModel.homotopyCounit
      (affineBaseModuleAssociatedFunctor A p)).app K))]
  dsimp only [targetPullbackCellIso, RingedSpace.modulePullbackDerivedCellIso]
  erw [Functor.CellModel.isoOfHomotopyModel_inv_homotopyCounit_app_assoc]
  erw [← (Functor.LeftDerived.Homotopy.functor
    (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))).map_comp_assoc,
    Functor.ModuleCatCellModel.totalLeftDerivedIso_inv_homotopyCounit_app]
  simp only [Iso.trans_inv, Functor.isoWhiskerRight_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp]
  erw [Category.id_comp, Category.id_comp]
  rfl

/-- The canonical comparison for the associated-module-first route is invertible.
The mixed cell comparison preserves the specified iterated counit; transport of its
left-derived universal property therefore identifies the canonical comparison as invertible. -/
theorem targetCompositionComparison_isIso
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A)) :
    IsIso (Functor.LeftDerived.Homotopy.Composition.comparison
      (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
      (affineBaseModuleAssociatedFunctor A p)
      (targetCompositeFunctor A A' p) (Iso.refl _)) := by
  letI := targetPullbackAdditive A A' p
  let F := Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p)
  let G := affineBaseModuleAssociatedFunctor A p
  let H := targetCompositeFunctor A A' p
  let e := Functor.isoWhiskerRight
      (Functor.ModuleCatCellModel.totalLeftDerivedIso G).symm
      (Functor.LeftDerived.Homotopy.functor F) ≪≫
    Functor.isoWhiskerLeft _ (targetPullbackCellIso A A' p).symm ≪≫
    targetCellCompositionIso A A' p
  apply (Functor.LeftDerived.Homotopy.Composition.isLeftDerivedFunctor_iff_isIso_comparison
    F G H (Iso.refl _)).mp
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension]
  rw [Functor.isRightKanExtension_iff_of_iso₂
    (Functor.LeftDerived.Homotopy.Composition.counit F G)
    (Functor.LeftDerived.Homotopy.Composition.counit F G ≫
      (Functor.LeftDerived.Homotopy.Composition.toDerivedIso F G H (Iso.refl _)).inv)
    (Functor.LeftDerived.Homotopy.Composition.toDerivedIso F G H (Iso.refl _)).symm
    (Iso.refl _) (by simp)]
  rw [← Functor.isLeftDerivedFunctor_iff_isRightKanExtension
    (Functor.LeftDerived.Homotopy.functor G ⋙ Functor.LeftDerived.Homotopy.functor F)
    (Functor.LeftDerived.Homotopy.Composition.counit F G ≫
      (Functor.LeftDerived.Homotopy.Composition.toDerivedIso F G H (Iso.refl _)).inv)
    (HomotopyCategory.quasiIso (ModuleCat A) (ComplexShape.up ℤ))]
  apply (Functor.isLeftDerivedFunctor_iff_of_iso
    (LF := Functor.LeftDerived.Homotopy.functor G ⋙ Functor.LeftDerived.Homotopy.functor F)
    (LF' := Functor.ModuleCatCellModel.derived H)
    (α := Functor.LeftDerived.Homotopy.Composition.counit F G ≫
      (Functor.LeftDerived.Homotopy.Composition.toDerivedIso F G H (Iso.refl _)).inv)
    (α' := Functor.ModuleCatCellModel.homotopyCounit H)
    (HomotopyCategory.quasiIso (ModuleCat A) (ComplexShape.up ℤ)) e ?_).mpr
      (Functor.ModuleCatCellModel.isLeftDerived H)
  exact targetCellCompositionIso_counit A A' p

/-- The target route uses the canonical composition comparison and its specified counit.
No compatibility witness is required from callers. -/
instance targetRoute
    (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A)) :
    TargetRoute A A' p :=
  (Functor.LeftDerived.Homotopy.Composition.isLeftDerivedFunctor_iff_isIso_comparison
    (Scheme.Modules.pullback (Scheme.AffineBaseChange.toSource A A' p))
    (affineBaseModuleAssociatedFunctor A p)
    (targetCompositeFunctor A A' p) (Iso.refl _)).2
      (targetCompositionComparison_isIso A A' p)

end AffineBaseChangeDerivedCompatibility

end AlgebraicGeometry.Scheme.Modules
