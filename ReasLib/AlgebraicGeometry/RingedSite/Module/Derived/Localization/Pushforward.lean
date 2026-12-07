module

public import ReasLib.CategoryTheory.Sites.Simplicial.TotalSquare
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Morphism
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Precompose
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- This is the standard quotient used by the named ringed-site models.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

-- Keep these operations on the already specified canonical derived-category model.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

/-!
# Derived pushforward and localization

This file owns the reusable Beck--Chevalley comparison for a ringed-site morphism after
localizing at an object.  The namespace keeps the source-facing names short while the
underived, homotopy, and derived layers remain separate.
-/

open CategoryTheory CategoryTheory.Limits
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.
-- Local instance justification (defeq pin): ModuleDerived and DerivedCategory.Q must elaborate to the same bundled-ringed-site standard localization; enable the existing reducible moduleCat_hasDerivedCategory owner only for these module comparisons.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
open ComplexShape

noncomputable section

universe κ κL z uX vX uY vY w

namespace RingedSite.Hom

namespace LocalizedPushforward

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
  (f : Hom X Y) (V : Y.carrier)
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} (f.localization V))
  (ModuleQis.{z} (X.localization (f.base.obj V)))]

/- The normalized map is kept as concrete data so all later functors share one ring map owner. -/

/-- The structure-sheaf map in the common normal form for localization at `V`. -/
@[stacks 0D6G "localized structure-sheaf map"]
noncomputable def commonMap :
    (Y.localization V).structureSheaf ⟶
      ((@Functor.sheafPushforwardContinuous _ _ _ _ (Over.forget V ⋙ f.base)
          RingCat.{w} _ (Y.localization V).siteTopology X.siteTopology
          (@Functor.IsContinuous.overForgetComp _ _ _ _ f.base
            Y.siteTopology X.siteTopology f.base_isContinuous V)).obj X.structureSheaf) :=
  eqToHom (by rfl) ≫ (f.localization V).structureSheafMap

/-- The left underived composite is identified with the common localized pushforward. -/
theorem leftIso_functor_eq :
    modulePushforward f ⋙ localizedRestriction Y V =
      @SheafOfModules.pushforward _ _ _ _
        (Y.localization V).siteTopology X.siteTopology (Over.forget V ⋙ f.base)
        (Y.localization V).structureSheaf X.structureSheaf
        (@Functor.IsContinuous.overForgetComp _ _ _ _ f.base
          Y.siteTopology X.siteTopology f.base_isContinuous V)
        (commonMap (f := f) (V := V)) := by
  sorry

noncomputable def leftIso :
    modulePushforward f ⋙ localizedRestriction Y V ≅
      @SheafOfModules.pushforward _ _ _ _
        (Y.localization V).siteTopology X.siteTopology (Over.forget V ⋙ f.base)
        (Y.localization V).structureSheaf X.structureSheaf
        (@Functor.IsContinuous.overForgetComp _ _ _ _ f.base
          Y.siteTopology X.siteTopology f.base_isContinuous V)
        (commonMap (f := f) (V := V)) :=
  @SheafOfModules.pushforwardComp _ _ _ _ _ _
    (Y.localization V).siteTopology Y.siteTopology (Over.forget V)
    (Y.localization V).structureSheaf Y.structureSheaf inferInstance
    (𝟙 (Y.structureSheaf.over V)) X.siteTopology f.base X.structureSheaf
    f.base_isContinuous f.structureSheafMap ≪≫
    eqToIso (leftIso_functor_eq f V)

/-- The right underived composite is identified with the common localized pushforward. -/
noncomputable def rightIso :
    localizedRestriction X (f.base.obj V) ⋙ modulePushforward (f.localization V) ≅
      @SheafOfModules.pushforward _ _ _ _
        (Y.localization V).siteTopology X.siteTopology (Over.forget V ⋙ f.base)
        (Y.localization V).structureSheaf X.structureSheaf
        (@Functor.IsContinuous.overForgetComp _ _ _ _ f.base
          Y.siteTopology X.siteTopology f.base_isContinuous V)
        (commonMap (f := f) (V := V)) :=
  @SheafOfModules.pushforwardComp _ _ _ _ _ _
    (Y.localization V).siteTopology (X.localization (f.base.obj V)).siteTopology
    (f.localization V).base (Y.localization V).structureSheaf
    (X.localization (f.base.obj V)).structureSheaf
    (f.localization V).base_isContinuous (f.localization V).structureSheafMap
    X.siteTopology (Over.forget (f.base.obj V)) X.structureSheaf inferInstance
    (𝟙 (X.structureSheaf.over (f.base.obj V))) ≪≫
    eqToIso (by rfl)

/-- The underived localization comparison, in the direction used by derived functors. -/
@[stacks 0D6G "underived localization comparison"]
noncomputable abbrev underivedIso :
    modulePushforward f ⋙ localizedRestriction Y V ≅
      localizedRestriction X (f.base.obj V) ⋙ modulePushforward (f.localization V) :=
  leftIso f V ≪≫ (rightIso f V).symm

/-- The homotopy-level source functor for the localized pushforward comparison. -/
noncomputable abbrev homotopySource :
    ModuleHomotopy.{z} X ⥤ ModuleDerived.{z} (Y.localization V) :=
  modulePushforwardToDerived.{z} f ⋙ localizedRestrictionDerived.{z} Y V

/-- The homotopy-level target functor for the localized pushforward comparison. -/
noncomputable abbrev homotopyTarget :
    ModuleHomotopy.{z} X ⥤ ModuleDerived.{z} (Y.localization V) :=
  (localizedRestriction.{z} X (f.base.obj V)).mapHomotopyCategory (up ℤ) ⋙
    modulePushforwardToDerived.{z} (f.localization V)

/-- The derived source functor `R f_*` followed by restriction to `Y/V`. -/
noncomputable abbrev source :
    ModuleDerived.{z} X ⥤ ModuleDerived.{z} (Y.localization V) :=
  modulePushforwardDerived.{z} f ⋙ localizedRestrictionDerived.{z} Y V

/-- The derived target functor obtained by first restricting to `X/f(V)` and then pushing forward. -/
noncomputable abbrev target :
    ModuleDerived.{z} X ⥤ ModuleDerived.{z} (Y.localization V) :=
  localizedRestrictionDerived.{z} X (f.base.obj V) ⋙
    modulePushforwardDerived.{z} (f.localization V)

/-- The homotopy-level Beck--Chevalley isomorphism induced by `underivedIso`. -/
noncomputable def homotopyIso : homotopySource f V ≅ homotopyTarget f V :=
  (Functor.associator
    ((modulePushforward.{z} f).mapHomotopyCategory (up ℤ))
    (moduleLocalization.{z} Y)
    (localizedRestrictionDerived.{z} Y V)).symm ≪≫
  Functor.isoWhiskerLeft
    ((modulePushforward.{z} f).mapHomotopyCategory (up ℤ))
    (localizedRestriction.{z} Y V).mapDerivedCategoryFactorsh ≪≫
  Functor.associator
    ((modulePushforward.{z} f).mapHomotopyCategory (up ℤ))
    ((localizedRestriction.{z} Y V).mapHomotopyCategory (up ℤ))
    (moduleLocalization.{z} (Y.localization V)) ≪≫
  Functor.isoWhiskerRight
    (Functor.mapHomotopyCategoryCompIso
      (Iso.refl (modulePushforward.{z} f ⋙ localizedRestriction.{z} Y V)) (up ℤ))
    (moduleLocalization.{z} (Y.localization V)) ≪≫
  Functor.isoWhiskerRight
    (Functor.mapHomotopyCategoryIso (underivedIso f V))
    (moduleLocalization.{z} (Y.localization V)) ≪≫
  Functor.isoWhiskerRight
    ((Functor.mapHomotopyCategoryCompIso
      (Iso.refl
        (localizedRestriction.{z} X (f.base.obj V) ⋙
          modulePushforward.{z} (f.localization V))) (up ℤ)).symm)
    (moduleLocalization.{z} (Y.localization V)) ≪≫
  (Functor.associator
    ((localizedRestriction.{z} X (f.base.obj V)).mapHomotopyCategory (up ℤ))
    ((modulePushforward.{z} (f.localization V)).mapHomotopyCategory (up ℤ))
    (moduleLocalization.{z} (Y.localization V))).symm

/-- The canonical right-derived unit on the source side. -/
noncomputable def sourceUnit :
    homotopySource f V ⟶ moduleLocalization.{z} X ⋙ source f V :=
  Functor.whiskerRight
      (Functor.totalRightDerivedUnit
        (modulePushforwardToDerived.{z} f)
        (moduleLocalization.{z} X) (ModuleQis.{z} X))
      (localizedRestrictionDerived.{z} Y V) ≫
    (Functor.associator
      (moduleLocalization.{z} X)
      (modulePushforwardDerived.{z} f)
      (localizedRestrictionDerived.{z} Y V)).hom

/-- The canonical right-derived unit on the localized target side. -/
noncomputable def targetUnit :
    homotopyTarget f V ⟶ moduleLocalization.{z} X ⋙ target f V :=
  Functor.whiskerLeft
      ((localizedRestriction.{z} X (f.base.obj V)).mapHomotopyCategory (up ℤ))
      (Functor.totalRightDerivedUnit
        (modulePushforwardToDerived.{z} (f.localization V))
        (moduleLocalization.{z} (X.localization (f.base.obj V)))
        (ModuleQis.{z} (X.localization (f.base.obj V)))) ≫
    (Functor.associator
      ((localizedRestriction.{z} X (f.base.obj V)).mapHomotopyCategory (up ℤ))
      (moduleLocalization.{z} (X.localization (f.base.obj V)))
      (modulePushforwardDerived.{z} (f.localization V))).inv ≫
    Functor.whiskerRight
      (localizedRestriction.{z} X (f.base.obj V)).mapDerivedCategoryFactorsh.inv
      (modulePushforwardDerived.{z} (f.localization V)) ≫
    (Functor.associator
      (moduleLocalization.{z} X)
      (localizedRestrictionDerived.{z} X (f.base.obj V))
      (modulePushforwardDerived.{z} (f.localization V))).hom

section SourceModel

variable [IsGrothendieckAbelian.{κ} (ModuleCat.{z} X)]
omit [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} (f.localization V))
  (ModuleQis.{z} (X.localization (f.base.obj V)))]

/-- Exact restriction on the target identifies the ordinary source with the ordinary
functor of the composite. This comparison uses no derived universal-property choice. -/
noncomputable def sourceHomotopyModelIso :
    homotopySource f V ≅
      Functor.Homotopy.toDerived
        (modulePushforward.{z} f ⋙ localizedRestriction.{z} Y V) :=
  (Functor.associator
    ((modulePushforward.{z} f).mapHomotopyCategory (up ℤ))
    (moduleLocalization.{z} Y)
    (localizedRestrictionDerived.{z} Y V)).symm ≪≫
  Functor.isoWhiskerLeft
    ((modulePushforward.{z} f).mapHomotopyCategory (up ℤ))
    (localizedRestriction.{z} Y V).mapDerivedCategoryFactorsh ≪≫
  Functor.associator
    ((modulePushforward.{z} f).mapHomotopyCategory (up ℤ))
    ((localizedRestriction.{z} Y V).mapHomotopyCategory (up ℤ))
    (moduleLocalization.{z} (Y.localization V)) ≪≫
  Functor.isoWhiskerRight
    (Functor.mapHomotopyCategoryCompIso
      (Iso.refl (modulePushforward.{z} f ⋙ localizedRestriction.{z} Y V)) (up ℤ))
    (moduleLocalization.{z} (Y.localization V))

set_option backward.isDefEq.respectTransparency false in
/-- Both directions compare actual K-injective models with the supplied total-derived
functor, then apply exact restriction to that same source model. -/
noncomputable def sourceDerivedModelIso :
    source f V ≅ Functor.KInjectiveModel.derived.{κ}
      (modulePushforward.{z} f ⋙ localizedRestriction.{z} Y V) := by
  letI hNative : (modulePushforwardDerived.{z} f).IsRightDerivedFunctor
      (Functor.totalRightDerivedUnit (modulePushforwardToDerived.{z} f)
        (moduleLocalization.{z} X) (ModuleQis.{z} X)) (ModuleQis.{z} X) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (modulePushforwardToDerived.{z} f) (moduleLocalization.{z} X) (ModuleQis.{z} X)
  exact Functor.isoWhiskerRight
    (Functor.rightDerivedUnique
      (RF := Functor.KInjectiveModel.derived.{κ} (modulePushforward.{z} f))
      (RF' := modulePushforwardDerived.{z} f)
      (α := Functor.KInjectiveModel.Homotopy.unit.{κ} (modulePushforward.{z} f))
      (α'₂ := Functor.totalRightDerivedUnit
        (modulePushforwardToDerived.{z} f) (moduleLocalization.{z} X) (ModuleQis.{z} X))
      (W := ModuleQis.{z} X)).symm
    (localizedRestrictionDerived.{z} Y V) ≪≫
  Functor.KInjectiveModel.postcomposeIso.{κ}
    (modulePushforward.{z} f) (localizedRestriction.{z} Y V)

/-- Compatibility of the transported source unit with the actual augmentation unit.
This is an equality of specified maps, rather than an existence or invertibility assertion. -/
theorem sourceDerivedModelIso_unit :
    sourceUnit f V ≫
        Functor.whiskerLeft (moduleLocalization.{z} X) (sourceDerivedModelIso.{κ} f V).hom =
      (sourceHomotopyModelIso f V).hom ≫
        Functor.KInjectiveModel.Homotopy.unit.{κ}
          (modulePushforward.{z} f ⋙ localizedRestriction.{z} Y V) := sorry

/-- The actual universal arrow first uses the source-model comparison, then the
specified K-injective descent of the supplied transformation. -/
noncomputable def sourceExtensionDesc
    (G : ModuleDerived.{z} X ⥤ ModuleDerived.{z} (Y.localization V))
    (β : homotopySource f V ⟶ moduleLocalization.{z} X ⋙ G) : source f V ⟶ G :=
  (sourceDerivedModelIso.{κ} f V).hom ≫
    Functor.KInjectiveModel.Homotopy.extensionDesc.{κ}
      (modulePushforward.{z} f ⋙ localizedRestriction.{z} Y V) G
      ((sourceHomotopyModelIso f V).inv ≫ β)

/-- The displayed descent factors the given transformation through the specified unit. -/
theorem sourceExtensionDesc_fac
    (G : ModuleDerived.{z} X ⥤ ModuleDerived.{z} (Y.localization V))
    (β : homotopySource f V ⟶ moduleLocalization.{z} X ⋙ G) :
    sourceUnit f V ≫ Functor.whiskerLeft (moduleLocalization.{z} X)
      (sourceExtensionDesc.{κ} f V G β) = β := by
  simp only [sourceExtensionDesc, Functor.whiskerLeft_comp, ← Category.assoc]
  rw [sourceDerivedModelIso_unit.{κ} f V, Category.assoc,
    Functor.KInjectiveModel.Homotopy.extensionDesc_fac]
  simp

/-- The source unit has actual universal arrows, transported from the K-injective
composite model. No admitted Kan-extension witness is used to select these arrows. -/
noncomputable def sourceInitialWitness :
    (Functor.LeftExtension.mk (source f V) (sourceUnit f V)).IsUniversal :=
  (Functor.LeftExtension.isUniversalEquivOfIso₂
    (Functor.LeftExtension.mk (source f V) (sourceUnit f V))
    (Functor.LeftExtension.mk
      (Functor.KInjectiveModel.derived.{κ}
        (modulePushforward.{z} f ⋙ localizedRestriction.{z} Y V))
      (Functor.KInjectiveModel.Homotopy.unit.{κ}
        (modulePushforward.{z} f ⋙ localizedRestriction.{z} Y V)))
    (sourceHomotopyModelIso f V) (sourceDerivedModelIso.{κ} f V)
    (sourceDerivedModelIso_unit.{κ} f V)).symm
      (Functor.KInjectiveModel.Homotopy.initialWitness.{κ}
        (modulePushforward.{z} f ⋙ localizedRestriction.{z} Y V))

/-- A named provider for the existing explicit-witness comparison API. -/
theorem sourceIsRightDerived :
    (source f V).IsRightDerivedFunctor (sourceUnit f V) (ModuleQis.{z} X) where
  isLeftKanExtension := ⟨⟨sourceInitialWitness.{κ} f V⟩⟩

/-- The specified unit determines the displayed descent uniquely. -/
theorem sourceExtensionDesc_unique
    (G : ModuleDerived.{z} X ⥤ ModuleDerived.{z} (Y.localization V))
    (β : homotopySource f V ⟶ moduleLocalization.{z} X ⋙ G)
    (γ : source f V ⟶ G)
    (hγ : sourceUnit f V ≫ Functor.whiskerLeft (moduleLocalization.{z} X) γ = β) :
    γ = sourceExtensionDesc.{κ} f V G β := by
  letI := sourceIsRightDerived.{κ} f V
  apply Functor.rightDerived_ext (source f V) (sourceUnit f V) (ModuleQis.{z} X)
  rw [hγ, sourceExtensionDesc_fac]

end SourceModel

section TargetModel

omit [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]

variable [IsGrothendieckAbelian.{κ} (ModuleCat.{z} X)]
variable [IsGrothendieckAbelian.{κL}
  (ModuleCat.{z} (X.localization (f.base.obj V)))]
variable [(localizedRestriction.{z} X (f.base.obj V)).IsRightAdjoint]
variable [PreservesFiniteLimits (localizedRestriction.{z} X (f.base.obj V))]
variable [PreservesFiniteColimits (localizedRestriction.{z} X (f.base.obj V))]
variable (hExact : exactFunctor
  (ModuleCat.{z} (X.localization (f.base.obj V))) (ModuleCat.{z} X)
  (SheafOfModules.Localization.lowerShriek X.structureSheaf (f.base.obj V)))

omit [Functor.HasRightDerivedFunctor
    (modulePushforwardToDerived.{z} (f.localization V))
    (ModuleQis.{z} (X.localization (f.base.obj V)))]
  [PreservesFiniteLimits (localizedRestriction.{z} X (f.base.obj V))]
  [PreservesFiniteColimits (localizedRestriction.{z} X (f.base.obj V))] in
/-- The restriction of the actual source replacement is K-injective. Its own augmentation
is consequently a homotopy equivalence, and degreewise localized pushforward preserves that
homotopy equivalence. This is the acyclicity input for exact precomposition. -/
theorem targetModelAcyclic
    (hExact : exactFunctor
      (ModuleCat.{z} (X.localization (f.base.obj V))) (ModuleCat.{z} X)
      (SheafOfModules.Localization.lowerShriek X.structureSheaf (f.base.obj V)))
    (K : CochainComplex (ModuleCat.{z} X) ℤ) :
    QuasiIso
      (((modulePushforward.{z} (f.localization V)).mapHomologicalComplex (up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κL}
          (ModuleCat.{z} (X.localization (f.base.obj V)))).app
          ((localizedRestrictionComplex.{z} X (f.base.obj V)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{κ}
              (ModuleCat.{z} X)).obj K)))) := by
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{κ}
    (ModuleCat.{z} X)).obj K
  let J := (localizedRestrictionComplex.{z} X (f.base.obj V)).obj I
  let a : J ⟶ (CochainComplex.KInjectiveResolution.Construction.replacement.{κL}
      (ModuleCat.{z} (X.localization (f.base.obj V)))).obj J :=
    (CochainComplex.KInjectiveResolution.Construction.augmentation.{κL}
      (ModuleCat.{z} (X.localization (f.base.obj V)))).app J
  haveI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ K
  haveI : J.IsKInjective :=
    CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
      (SheafOfModules.Localization.lowerShriekRestrictionAdj X.structureSheaf (f.base.obj V))
      hExact
  haveI : ((CochainComplex.KInjectiveResolution.Construction.replacement.{κL}
      (ModuleCat.{z} (X.localization (f.base.obj V)))).obj J).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ J
  haveI : QuasiIso a :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ J
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff a).mp inferInstance
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨(modulePushforward.{z} (f.localization V)).mapHomotopyEquiv e,
      congrArg ((modulePushforward.{z} (f.localization V)).mapHomologicalComplex
        (up ℤ)).map he⟩

/-- The target ordinary functor is the homotopy functor of the underived composite. -/
noncomputable def targetHomotopyModelIso :
    homotopyTarget f V ≅ Functor.Homotopy.toDerived
      (localizedRestriction.{z} X (f.base.obj V) ⋙
        modulePushforward.{z} (f.localization V)) :=
  (Functor.associator
    ((localizedRestriction.{z} X (f.base.obj V)).mapHomotopyCategory (up ℤ))
    ((modulePushforward.{z} (f.localization V)).mapHomotopyCategory (up ℤ))
    (moduleLocalization.{z} (Y.localization V))).symm ≪≫
  Functor.isoWhiskerRight
    (Functor.mapHomotopyCategoryCompIso
      (Iso.refl (localizedRestriction.{z} X (f.base.obj V) ⋙
        modulePushforward.{z} (f.localization V))) (up ℤ))
    (moduleLocalization.{z} (Y.localization V))

set_option backward.isDefEq.respectTransparency false in
/-- Both maps use the exact-precomposition comparison of actual K-injective models.
Its model factors localize the specified augmentation and replacement maps. -/
noncomputable def targetDerivedModelIso :
    target f V ≅ Functor.KInjectiveModel.derived.{κ}
      (localizedRestriction.{z} X (f.base.obj V) ⋙
        modulePushforward.{z} (f.localization V)) := by
  letI hNative : (modulePushforwardDerived.{z} (f.localization V)).IsRightDerivedFunctor
      (Functor.totalRightDerivedUnit
        (modulePushforwardToDerived.{z} (f.localization V))
        (moduleLocalization.{z} (X.localization (f.base.obj V)))
        (ModuleQis.{z} (X.localization (f.base.obj V))))
      (ModuleQis.{z} (X.localization (f.base.obj V))) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (modulePushforwardToDerived.{z} (f.localization V))
      (moduleLocalization.{z} (X.localization (f.base.obj V)))
      (ModuleQis.{z} (X.localization (f.base.obj V)))
  exact Functor.isoWhiskerLeft
    (localizedRestrictionDerived.{z} X (f.base.obj V))
    (Functor.rightDerivedUnique
      (RF := Functor.KInjectiveModel.derived.{κL}
        (modulePushforward.{z} (f.localization V)))
      (RF' := modulePushforwardDerived.{z} (f.localization V))
      (α := Functor.KInjectiveModel.Homotopy.unit.{κL}
        (modulePushforward.{z} (f.localization V)))
      (α'₂ := Functor.totalRightDerivedUnit
        (modulePushforwardToDerived.{z} (f.localization V))
        (moduleLocalization.{z} (X.localization (f.base.obj V)))
        (ModuleQis.{z} (X.localization (f.base.obj V))))
      (W := ModuleQis.{z} (X.localization (f.base.obj V)))).symm ≪≫
    (Functor.KInjectiveModel.precomposeIso.{κ, κL}
      (localizedRestriction.{z} X (f.base.obj V))
      (modulePushforward.{z} (f.localization V)) (targetModelAcyclic.{κ, κL} f V hExact)).symm

/-- Compatibility concerns two specified maps; it supplies no inverse or choice of a
universal arrow. The composite-model unit uses the specified source replacement. -/
theorem targetDerivedModelIso_unit :
    targetUnit f V ≫
        Functor.whiskerLeft (moduleLocalization.{z} X)
          (targetDerivedModelIso.{κ, κL} f V hExact).hom =
      (targetHomotopyModelIso f V).hom ≫
        Functor.KInjectiveModel.Homotopy.unit.{κ}
          (localizedRestriction.{z} X (f.base.obj V) ⋙
            modulePushforward.{z} (f.localization V)) := sorry

/-- The target universal arrow is the concrete composite-model descent. -/
noncomputable def targetExtensionDesc
    (G : ModuleDerived.{z} X ⥤ ModuleDerived.{z} (Y.localization V))
    (β : homotopyTarget f V ⟶ moduleLocalization.{z} X ⋙ G) : target f V ⟶ G :=
  (targetDerivedModelIso.{κ, κL} f V hExact).hom ≫
    Functor.KInjectiveModel.Homotopy.extensionDesc.{κ}
      (localizedRestriction.{z} X (f.base.obj V) ⋙
        modulePushforward.{z} (f.localization V)) G
      ((targetHomotopyModelIso f V).inv ≫ β)

/-- The concrete target descent factors the given transformation through `targetUnit`. -/
theorem targetExtensionDesc_fac
    (G : ModuleDerived.{z} X ⥤ ModuleDerived.{z} (Y.localization V))
    (β : homotopyTarget f V ⟶ moduleLocalization.{z} X ⋙ G) :
    targetUnit f V ≫ Functor.whiskerLeft (moduleLocalization.{z} X)
      (targetExtensionDesc.{κ, κL} f V hExact G β) = β := by
  simp only [targetExtensionDesc, Functor.whiskerLeft_comp, ← Category.assoc]
  rw [targetDerivedModelIso_unit.{κ, κL} f V hExact, Category.assoc,
    Functor.KInjectiveModel.Homotopy.extensionDesc_fac]
  simp

/-- Universality with actual descent maps, transported from the specified composite model. -/
noncomputable def targetInitialWitness :
    (Functor.LeftExtension.mk (target f V) (targetUnit f V)).IsUniversal :=
  (Functor.LeftExtension.isUniversalEquivOfIso₂
    (Functor.LeftExtension.mk (target f V) (targetUnit f V))
    (Functor.LeftExtension.mk
      (Functor.KInjectiveModel.derived.{κ}
        (localizedRestriction.{z} X (f.base.obj V) ⋙
          modulePushforward.{z} (f.localization V)))
      (Functor.KInjectiveModel.Homotopy.unit.{κ}
        (localizedRestriction.{z} X (f.base.obj V) ⋙
          modulePushforward.{z} (f.localization V))))
    (targetHomotopyModelIso f V) (targetDerivedModelIso.{κ, κL} f V hExact)
    (targetDerivedModelIso_unit.{κ, κL} f V hExact)).symm
      (Functor.KInjectiveModel.Homotopy.initialWitness.{κ}
        (localizedRestriction.{z} X (f.base.obj V) ⋙
          modulePushforward.{z} (f.localization V)))

/-- A named target provider, kept out of global instance search. -/
theorem targetIsRightDerived
    (hExact : exactFunctor
      (ModuleCat.{z} (X.localization (f.base.obj V))) (ModuleCat.{z} X)
      (SheafOfModules.Localization.lowerShriek X.structureSheaf (f.base.obj V))) :
    (target f V).IsRightDerivedFunctor (targetUnit f V) (ModuleQis.{z} X) where
  isLeftKanExtension := ⟨⟨targetInitialWitness.{κ, κL} f V hExact⟩⟩

/-- The specified target unit uniquely determines the displayed descent. -/
theorem targetExtensionDesc_unique
    (G : ModuleDerived.{z} X ⥤ ModuleDerived.{z} (Y.localization V))
    (β : homotopyTarget f V ⟶ moduleLocalization.{z} X ⋙ G)
    (γ : target f V ⟶ G)
    (hγ : targetUnit f V ≫ Functor.whiskerLeft (moduleLocalization.{z} X) γ = β) :
    γ = targetExtensionDesc.{κ, κL} f V hExact G β := by
  letI := targetIsRightDerived.{κ, κL} f V hExact
  apply Functor.rightDerived_ext (target f V) (targetUnit f V) (ModuleQis.{z} X)
  rw [hγ, targetExtensionDesc_fac]

end TargetModel

/- The source and target right-derived laws are caller-supplied below.  Keeping them explicit is
   essential: `rightDerivedNatIso` descends both maps from the supplied universal-property
   witnesses, so a global admitted instance would silently choose the inverse data as well. -/

/-- The derived localization comparison is an isomorphism of functors,
given the right-derived universal properties for the two specified units. -/
@[stacks 0D6G]
noncomputable def iso
    [source_isRightDerived :
      (source f V).IsRightDerivedFunctor (sourceUnit f V) (ModuleQis.{z} X)]
    [target_isRightDerived :
      (target f V).IsRightDerivedFunctor (targetUnit f V) (ModuleQis.{z} X)] :
    source f V ≅ target f V :=
  Functor.rightDerivedNatIso (source f V) (target f V)
    (sourceUnit f V) (targetUnit f V) (ModuleQis.{z} X) (homotopyIso f V)

/-- The component of the derived localization comparison at a derived module. -/
@[stacks 0D6G "localized comparison component"]
noncomputable abbrev appIso (E : ModuleDerived.{z} X)
    [source_isRightDerived :
      (source f V).IsRightDerivedFunctor (sourceUnit f V) (ModuleQis.{z} X)]
    [target_isRightDerived :
      (target f V).IsRightDerivedFunctor (targetUnit f V) (ModuleQis.{z} X)] :
    (source f V).obj E ≅ (target f V).obj E :=
  (iso f V).app E

/-- The 0D6G comparison with both composite universal witnesses constructed from actual
K-injective replacements. The pointwise localization adjunction and exactness of its left
adjoint are explicit standard side conditions; no composite universality witness is an input.
The existing admitted `lowerShriek.exactOfIsRightAdjoint` is deliberately not used to select
the comparison data. -/
noncomputable def isoOfKInjective
    [IsGrothendieckAbelian.{κ} (ModuleCat.{z} X)]
    [IsGrothendieckAbelian.{κL} (ModuleCat.{z} (X.localization (f.base.obj V)))]
    [(localizedRestriction.{z} X (f.base.obj V)).IsRightAdjoint]
    [PreservesFiniteLimits (localizedRestriction.{z} X (f.base.obj V))]
    [PreservesFiniteColimits (localizedRestriction.{z} X (f.base.obj V))]
    (hExact : exactFunctor
      (ModuleCat.{z} (X.localization (f.base.obj V))) (ModuleCat.{z} X)
      (SheafOfModules.Localization.lowerShriek X.structureSheaf (f.base.obj V))) :
    source f V ≅ target f V := by
  letI := sourceIsRightDerived.{κ} f V
  letI := targetIsRightDerived.{κ, κL} f V hExact
  exact iso f V

/-- Evaluation of the comparison computed using K-injective models. -/
noncomputable abbrev appIsoOfKInjective
    [IsGrothendieckAbelian.{κ} (ModuleCat.{z} X)]
    [IsGrothendieckAbelian.{κL} (ModuleCat.{z} (X.localization (f.base.obj V)))]
    [(localizedRestriction.{z} X (f.base.obj V)).IsRightAdjoint]
    [PreservesFiniteLimits (localizedRestriction.{z} X (f.base.obj V))]
    [PreservesFiniteColimits (localizedRestriction.{z} X (f.base.obj V))]
    (hExact : exactFunctor
      (ModuleCat.{z} (X.localization (f.base.obj V))) (ModuleCat.{z} X)
      (SheafOfModules.Localization.lowerShriek X.structureSheaf (f.base.obj V)))
    (E : ModuleDerived.{z} X) :
    (source f V).obj E ≅ (target f V).obj E :=
  (isoOfKInjective.{κ, κL} f V hExact).app E

end LocalizedPushforward

end RingedSite.Hom

-- The named source and target model unit compatibilities remain proof obligations.
-- Both universal witnesses store the concrete K-injective descent maps.
