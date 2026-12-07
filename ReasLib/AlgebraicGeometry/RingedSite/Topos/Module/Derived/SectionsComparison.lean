module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy

@[expose] public section

open CategoryTheory ComplexShape

universe uX vX uY vY w

namespace RingedSite.ToposHom

-- Local instance justification (defeq pin): derived presentations must be Hom.ModuleDerived, rather than a newly chosen localization.
attribute [local instance] Hom.moduleCat_hasDerivedCategory
-- Local instance justification (proof-local temporary data): homotopy lifts use the canonical additivity theorem for module-valued sections.
attribute [local instance] Hom.moduleGlobalSectionsFunctor_additive
-- Local instance justification (defeq pin): sections units must use the existence certificate defining Hom.moduleDerivedGlobalSections.
attribute [local instance] Hom.moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [IsGrothendieckAbelian (RingedSite.ModuleCat.{w} X)]
variable [IsGrothendieckAbelian (RingedSite.ModuleCat.{w} Y)]
variable (f : ToposHom X Y)

/-- Exact restriction of global-section scalars on derived categories. -/
noncomputable abbrev globalSectionsRestrictionDerived :=
  f.globalSectionsRestriction.mapDerivedCategory

/-- The homotopy-level scalar-restricted sections functor. -/
noncomputable abbrev sectionsSource :=
  Hom.moduleGlobalSectionsToModuleDerived.{w} X ⋙ f.globalSectionsRestrictionDerived

/-- The homotopy-level direct image followed by sections. -/
noncomputable abbrev sectionsTarget :=
  (@Functor.mapHomotopyCategory _ _ _ _ _ _ _ f.modulePushforward
    (modulePushforward_additive f) (up ℤ)) ⋙ Hom.moduleGlobalSectionsToModuleDerived.{w} Y

/-- Derived sections followed by exact scalar restriction. -/
noncomputable abbrev sectionsSourceDerived :=
  Hom.moduleDerivedGlobalSections.{w} X ⋙ f.globalSectionsRestrictionDerived

/-- Derived direct image followed by derived sections. -/
noncomputable abbrev sectionsTargetDerived :=
  (@modulePushforwardDerived _ _ _ _ f _ _
    (modulePushforwardToDerived.hasRightDerived f)) ⋙ Hom.moduleDerivedGlobalSections.{w} Y

/-- The source right-derived unit is the usual sections unit with scalars restricted. -/
noncomputable def sectionsSourceUnit :
    f.sectionsSource ⟶ Hom.moduleLocalization.{w} X ⋙ f.sectionsSourceDerived :=
  Functor.whiskerRight
    (Functor.totalRightDerivedUnit (Hom.moduleGlobalSectionsToModuleDerived.{w} X)
      (Hom.moduleLocalization.{w} X) (Hom.ModuleQis.{w} X))
    f.globalSectionsRestrictionDerived ≫ (Functor.associator _ _ _).hom

/-- The target unit first derives sections and then derives direct image. -/
noncomputable def sectionsTargetUnit :
    f.sectionsTarget ⟶ Hom.moduleLocalization.{w} X ⋙ f.sectionsTargetDerived :=
  Functor.whiskerLeft (@Functor.mapHomotopyCategory _ _ _ _ _ _ _ f.modulePushforward
    (modulePushforward_additive f) (up ℤ))
    (Functor.totalRightDerivedUnit (Hom.moduleGlobalSectionsToModuleDerived.{w} Y)
      (Hom.moduleLocalization.{w} Y) (Hom.ModuleQis.{w} Y)) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      (@Functor.totalRightDerivedUnit _ _ _ _ _ _ (modulePushforwardToDerived f)
        (Hom.moduleLocalization.{w} X) (Hom.ModuleQis.{w} X) inferInstance
        (modulePushforwardToDerived.hasRightDerived f))
      (Hom.moduleDerivedGlobalSections.{w} Y) ≫ (Functor.associator _ _ _).hom

/-- Exact scalar restriction preserves the right-derived sections model. -/
theorem sectionsSource_isRightDerived :
    f.sectionsSourceDerived.IsRightDerivedFunctor f.sectionsSourceUnit (Hom.ModuleQis.{w} X) := by
  exact Functor.KInjectiveModel.Homotopy.postcompose
    (Hom.moduleGlobalSectionsFunctor.{w} X) (Hom.moduleDerivedGlobalSections.{w} X)
    (Functor.totalRightDerivedUnit (Hom.moduleGlobalSectionsToModuleDerived.{w} X)
      (Hom.moduleLocalization.{w} X) (Hom.ModuleQis.{w} X))
    f.globalSectionsRestrictionDerived

/-- Direct image followed by sections computes derived sections on the source. -/
theorem sectionsTarget_isRightDerived :
    f.sectionsTargetDerived.IsRightDerivedFunctor f.sectionsTargetUnit (Hom.ModuleQis.{w} X) := sorry

/-- The underived sections isomorphism transported to homotopy categories. -/
noncomputable def sectionsHomotopyIso :
    (Hom.moduleGlobalSectionsFunctor.{w} X ⋙ f.globalSectionsRestriction).mapHomotopyCategory (up ℤ) ≅
      (@Functor.mapHomotopyCategory _ _ _ _ _ _ _
        (f.modulePushforward ⋙ Hom.moduleGlobalSectionsFunctor.{w} Y)
        (Functor.additive_of_iso f.moduleGlobalSectionsPushforwardIso.symm) (up ℤ)) where
  hom := @NatTrans.mapHomotopyCategory _ _ _ _ _ _ _ _ _ inferInstance
    (Functor.additive_of_iso f.moduleGlobalSectionsPushforwardIso.symm)
    f.moduleGlobalSectionsPushforwardIso.inv (up ℤ)
  inv := @NatTrans.mapHomotopyCategory _ _ _ _ _ _ _ _ _
    (Functor.additive_of_iso f.moduleGlobalSectionsPushforwardIso.symm) inferInstance
    f.moduleGlobalSectionsPushforwardIso.hom (up ℤ)
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategory_comp,
      f.moduleGlobalSectionsPushforwardIso.inv_hom_id, NatTrans.mapHomotopyCategory_id]
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategory_comp,
      f.moduleGlobalSectionsPushforwardIso.hom_inv_id, NatTrans.mapHomotopyCategory_id]

/-- Canonical homotopy-level comparison, including the exact restriction's
localization factorization. -/
noncomputable def sectionsHomotopyComparison : f.sectionsSource ≅ f.sectionsTarget :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((Hom.moduleGlobalSectionsFunctor.{w} X).mapHomotopyCategory (up ℤ))
      f.globalSectionsRestriction.mapDerivedCategoryFactorsh ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso
        (Iso.refl (Hom.moduleGlobalSectionsFunctor.{w} X ⋙ f.globalSectionsRestriction)) (up ℤ))
      DerivedCategory.Qh ≪≫
    Functor.isoWhiskerRight f.sectionsHomotopyIso DerivedCategory.Qh ≪≫
    Functor.isoWhiskerRight
      (@Functor.mapHomotopyCategoryCompIso _ _ _ _ _ _ _ _ _ _ _ _ _
        (Iso.refl (f.modulePushforward ⋙ Hom.moduleGlobalSectionsFunctor.{w} Y))
        (modulePushforward_additive f) inferInstance
        (Functor.additive_of_iso f.moduleGlobalSectionsPushforwardIso.symm) (up ℤ)).symm
      DerivedCategory.Qh ≪≫ Functor.associator _ _ _

noncomputable abbrev sectionsReplacement :=
  CochainComplex.KInjectiveResolution.Construction.replacement (ModuleCat.{w} X)

noncomputable abbrev sectionsAugmentation :=
  CochainComplex.KInjectiveResolution.Construction.augmentation (ModuleCat.{w} X)

/-- The source cochain unit uses the existing global-sections unit and exact
restriction, with the standard homotopy/cochain comparison. -/
noncomputable def sectionsSourceCochainUnit :
    HomotopyCategory.quotient (ModuleCat.{w} X) (up ℤ) ⋙ f.sectionsSource ⟶
      DerivedCategory.Q ⋙ f.sectionsSourceDerived :=
  (Functor.associator _ _ _).inv ≫
    (Functor.isoWhiskerRight
      (Functor.Homotopy.cochainIso (Hom.moduleGlobalSectionsFunctor.{w} X))
      f.globalSectionsRestrictionDerived).hom ≫
    Functor.whiskerRight
      (Functor.RightDerived.Homotopy.cochainUnit (Hom.moduleGlobalSectionsFunctor.{w} X))
      f.globalSectionsRestrictionDerived ≫ (Functor.associator _ _ _).hom

set_option backward.isDefEq.respectTransparency false in
/-- The actual global-sections cochain unit is invertible on the specified
K-injective replacement, by comparison with the existing K-injective model. -/
theorem sectionsGlobalUnitOnReplacement_isIso
    (A : CochainComplex (ModuleCat.{w} X) ℤ) :
    IsIso ((Functor.RightDerived.Homotopy.cochainUnit
      (Hom.moduleGlobalSectionsFunctor.{w} X)).app
      ((sectionsReplacement (X := X)).obj A)) := by
  let F := Hom.moduleGlobalSectionsFunctor.{w} X
  let R := sectionsReplacement (X := X)
  let η := sectionsAugmentation (X := X)
  let I := R.obj A
  let q := HomotopyCategory.quotient (ModuleCat.{w} X) (up ℤ)
  let W := HomotopyCategory.quasiIso (ModuleCat.{w} X) (up ℤ)
  haveI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
      (ModuleCat.{w} X) A
  haveI : (R.obj I).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
      (ModuleCat.{w} X) I
  let φ : I ⟶ R.obj I := η.app I
  have hη := CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso
    (ModuleCat.{w} X) I
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff φ).mp hη
  haveI : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map φ) :=
    _root_.homotopyEquivalences_le_quasiIso _ _ _
      ⟨F.mapHomotopyEquiv e, congrArg (F.mapHomologicalComplex _).map he⟩
  haveI : IsIso ((Functor.KInjectiveModel.ordinaryCochain F).map φ) := by
    change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map φ))
    infer_instance
  haveI : IsIso ((Functor.KInjectiveModel.unit F).app I) := by
    simp only [Functor.KInjectiveModel.unit, NatTrans.comp_app,
      Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Category.id_comp]
    change IsIso ((Functor.KInjectiveModel.ordinaryCochain F).map φ ≫
      (Functor.KInjectiveModel.fac F).inv.app I)
    infer_instance
  haveI : IsIso ((Functor.KInjectiveModel.Homotopy.unit F).app (q.obj I)) := by
    change IsIso ((Functor.KInjectiveModel.Homotopy.unitOnCochains F).app I)
    simp only [Functor.KInjectiveModel.Homotopy.unitOnCochains,
      NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
      Functor.associator_hom_app]
    infer_instance
  let eRF := Functor.rightDerivedUnique
    (RF := Functor.KInjectiveModel.derived F)
    (RF' := Functor.RightDerived.Homotopy.functor F)
    (α := Functor.KInjectiveModel.Homotopy.unit F)
    (α'₂ := Functor.RightDerived.Homotopy.unit F) (W := W)
  have h := NatTrans.congr_app
    (Functor.rightDerivedNatTrans_fac
      (Functor.KInjectiveModel.derived F) (Functor.RightDerived.Homotopy.functor F)
      (Functor.KInjectiveModel.Homotopy.unit F)
      (Functor.RightDerived.Homotopy.unit F) W (𝟙 _)) (q.obj I)
  change (Functor.KInjectiveModel.Homotopy.unit F).app (q.obj I) ≫
    eRF.hom.app (DerivedCategory.Qh.obj (q.obj I)) =
      𝟙 _ ≫ (Functor.RightDerived.Homotopy.unit F).app (q.obj I) at h
  haveI : IsIso ((Functor.RightDerived.Homotopy.unit F).app (q.obj I)) := by
    rw [Category.id_comp] at h
    rw [← h]
    infer_instance
  change IsIso ((Functor.RightDerived.Homotopy.cochainUnit F).app I)
  simp only [Functor.RightDerived.Homotopy.cochainUnit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  change IsIso ((Functor.Homotopy.cochainIso F).inv.app I ≫
    (Functor.RightDerived.Homotopy.unit F).app (q.obj I) ≫ 𝟙 _ ≫
    (Functor.RightDerived.Homotopy.functor F).map
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{w} X)).hom.app I))
  infer_instance

/-- On the specified K-injective replacement the fixed source unit is invertible. -/
theorem sectionsSourceUnitOnReplacement_isIso :
    IsIso (Functor.whiskerLeft (sectionsReplacement (X := X)) f.sectionsSourceCochainUnit) := by
  haveI : ∀ A, IsIso ((Functor.whiskerLeft (sectionsReplacement (X := X))
      f.sectionsSourceCochainUnit).app A) := by
    intro A
    letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
      (ModuleCat.{w} X) A
    letI := sectionsGlobalUnitOnReplacement_isIso (X := X) A
    change IsIso (𝟙 _ ≫
      f.globalSectionsRestrictionDerived.map
        ((Functor.Homotopy.cochainIso (Hom.moduleGlobalSectionsFunctor.{w} X)).hom.app
          ((sectionsReplacement (X := X)).obj A)) ≫
      f.globalSectionsRestrictionDerived.map
        ((Functor.RightDerived.Homotopy.cochainUnit
          (Hom.moduleGlobalSectionsFunctor.{w} X)).app
          ((sectionsReplacement (X := X)).obj A)) ≫ 𝟙 _)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The target cochain unit is the specified target unit on homotopy classes. -/
noncomputable def sectionsTargetCochainUnit :
    HomotopyCategory.quotient (ModuleCat.{w} X) (up ℤ) ⋙ f.sectionsTarget ⟶
      DerivedCategory.Q ⋙ f.sectionsTargetDerived :=
  Functor.whiskerLeft (HomotopyCategory.quotient (ModuleCat.{w} X) (up ℤ))
      f.sectionsTargetUnit ≫ (Functor.associator _ _ _).inv ≫
    (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (ModuleCat.{w} X))
      f.sectionsTargetDerived).hom

/-- Localizing the actual augmentation gives a natural isomorphism after any
functor on the existing derived category. -/
theorem sectionsAugmentation_isIso
    (G : Hom.ModuleDerived.{w} X ⥤ Hom.ModuleSections.Derived.{w} Y) :
    IsIso (Functor.whiskerRight (sectionsAugmentation (X := X)) (DerivedCategory.Q ⋙ G)) := by
  haveI : ∀ A, IsIso ((Functor.whiskerRight (sectionsAugmentation (X := X))
      (DerivedCategory.Q ⋙ G)).app A) := by
    intro A
    letI := CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso
      (ModuleCat.{w} X) A
    change IsIso (G.map (DerivedCategory.Q.map ((sectionsAugmentation (X := X)).app A)))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The comparison on a cochain input uses its actual replacement: move the
source along the augmentation, invert its fixed unit on the K-injective input,
apply the underived comparison and target unit, then return along augmentation. -/
noncomputable def sectionsPushforwardComparisonOnCochains :
    DerivedCategory.Q ⋙ f.sectionsSourceDerived ⟶
      DerivedCategory.Q ⋙ f.sectionsTargetDerived :=
  letI := sectionsSourceUnitOnReplacement_isIso f
  let targetAug := Functor.whiskerRight (sectionsAugmentation (X := X))
    (DerivedCategory.Q ⋙ f.sectionsTargetDerived)
  let hTargetAug : IsIso targetAug :=
    sectionsAugmentation_isIso (X := X) (Y := Y) f.sectionsTargetDerived
  Functor.whiskerRight (sectionsAugmentation (X := X))
      (DerivedCategory.Q ⋙ f.sectionsSourceDerived) ≫
    inv (Functor.whiskerLeft (sectionsReplacement (X := X)) f.sectionsSourceCochainUnit) ≫
    Functor.whiskerLeft (sectionsReplacement (X := X))
      (Functor.whiskerLeft (HomotopyCategory.quotient (ModuleCat.{w} X) (up ℤ))
        f.sectionsHomotopyComparison.hom ≫ f.sectionsTargetCochainUnit) ≫
    @CategoryTheory.inv _ _ _ _ targetAug hTargetAug

/-- The specified forward comparison descends the displayed cochain formula
using the native localization, without selecting a right-derived universal map. -/
noncomputable def derivedGlobalSectionsPushforwardHom :
    f.sectionsSourceDerived ⟶ f.sectionsTargetDerived :=
  Localization.liftNatTrans (DerivedCategory.Q (C := ModuleCat.{w} X))
    (HomologicalComplex.quasiIso (ModuleCat.{w} X) (up ℤ))
    _ _ f.sectionsSourceDerived f.sectionsTargetDerived
    f.sectionsPushforwardComparisonOnCochains

/-- On a cochain representative the descended comparison retains exactly the
displayed replacement formula. -/
theorem derivedGlobalSectionsPushforwardHom_app_Q
    (A : CochainComplex (ModuleCat.{w} X) ℤ) :
    f.derivedGlobalSectionsPushforwardHom.app (DerivedCategory.Q.obj A) =
      f.sectionsPushforwardComparisonOnCochains.app A := by
  simp [derivedGlobalSectionsPushforwardHom, Localization.liftNatTrans_app]

/-- The displayed canonical comparison is invertible. This named property is
the remaining derived-composition proof obligation. -/
theorem derivedGlobalSectionsPushforwardHom_isIso :
    IsIso (derivedGlobalSectionsPushforwardHom f) := sorry

/-- The reverse map is the unique inverse of the specified forward comparison. -/
noncomputable def derivedGlobalSectionsPushforwardIso :
    f.sectionsSourceDerived ≅ f.sectionsTargetDerived :=
  letI := derivedGlobalSectionsPushforwardHom_isIso f
  asIso (derivedGlobalSectionsPushforwardHom f)

@[simp]
theorem derivedGlobalSectionsPushforwardIso_hom :
    (derivedGlobalSectionsPushforwardIso f).hom =
      derivedGlobalSectionsPushforwardHom f := rfl

end RingedSite.ToposHom
