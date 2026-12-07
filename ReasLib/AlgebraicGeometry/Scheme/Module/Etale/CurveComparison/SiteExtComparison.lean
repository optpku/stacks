module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.HomDerivedExt
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.MappedResolutionComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AmbientSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import ReasLib.CategoryTheory.Sites.ModuleSheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.FilteredColimitNative
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite ComplexShape
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u w

namespace ActualSiteExt
variable (Y : Scheme.{u}) (Λ : Type (u + 1)) [CommRing Λ]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [Y.smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]

-- Select the supplied additive sheafification and the universe-bounded module
-- sheafification before searching for their induced categorical structures.
local instance : HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  HasSheafify.isRightAdjoint

local instance : HasSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  GrothendieckTopology.moduleHasSheafify.{u + 1, u, u + 1, u + 1}
    Y.smallEtaleTopology Λ

/-- The actual underlying additive sheaf functor. -/
abbrev moduleForget := sheafCompose Y.smallEtaleTopology
  (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})

/-- Evaluation of additive sheaves on the identity étale object. -/
def abSections : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ AddCommGrpCat.{u + 1}).obj (op (AlgebraicGeometry.Scheme.Etale.globalEtale Y))

/-- Additive sections preserve addition on maps. -/
instance abSections_additive : (abSections Y).Additive := sorry

/-- Module sections preserve addition on maps. -/
instance moduleSections_additive : (AmbientAssociatedSheaf.sections (X := Y) Λ).Additive := sorry

/-- Forgetting module structure is exact on sheaves; injective preservation is not asserted. -/
instance moduleForget_preservesFiniteLimits : PreservesFiniteLimits (moduleForget Y Λ) := sorry

/-- Forgetting module structure preserves finite colimits of sheaves. -/
instance moduleForget_preservesFiniteColimits : PreservesFiniteColimits (moduleForget Y Λ) := sorry

/-- The two underived sections routes have literally the same underlying section maps. -/
def forgetSectionsIso :
    AmbientAssociatedSheaf.sections (X := Y) Λ ⋙ forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1} ≅
      moduleForget Y Λ ⋙ abSections Y :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- The actual constant integer sheaf that corepresents global additive sections. -/
abbrev integerSheaf : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- Hom from the integer sheaf is identified with sections by evaluation at one
through the constant-sheaf adjunction (expressed using the canonical H-zero equivalence). -/
def homSectionsIso : ActualHomDerivedExt.homFunctor (integerSheaf Y) ≅ abSections Y :=
  NatIso.ofComponents
    (fun F ↦ (Ext.addEquiv₀.symm.trans
      (Sheaf.H.equiv₀ F (MorphismProperty.Over.mkIdTerminal @Etale Y))).toAddCommGrpIso)
    (fun _ ↦ sorry)

variable [EnoughInjectives (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))]

/-- The normalized additive sections/Ext comparison uses actual derived Hom and resolution classes. -/
def abDerivedSectionsExtIso (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    ((abSections Y).rightDerived n).obj F ≅ (Sheaf.functorH Y.smallEtaleTopology n).obj F :=
  ((NatIso.rightDerived (homSectionsIso Y) n).app F).symm ≪≫
    ActualHomDerivedExt.rightDerivedIso (integerSheaf Y) (injectiveResolution F) n

/-- Forgetting module coefficients commutes with homology through its exact functor comparison. -/
def forgetHomologyIso (K : CochainComplex (ModuleCat.{u + 1} Λ) ℕ) (n : ℕ) :
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj (K.homology n) ≅
      (((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapHomologicalComplex (up ℕ)).obj K).homology n :=
  (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapIso
      ((HomologicalComplex.homologyFunctorIso _ (up ℕ) n).app K) ≪≫
    ((K.sc n).mapHomologyIso (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).symm ≪≫
    ((HomologicalComplex.homologyFunctorIso _ (up ℕ) n).app
      (((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapHomologicalComplex (up ℕ)).obj K)).symm

/-- The section-complex comparison applies the actual underived scalar-forgetting isomorphism termwise. -/
def sectionsComplexIso {F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (I : InjectiveResolution F) :
    ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapHomologicalComplex (up ℕ)).obj
        (((AmbientAssociatedSheaf.sections (X := Y) Λ).mapHomologicalComplex (up ℕ)).obj I.cocomplex) ≅
      ((abSections Y).mapHomologicalComplex (up ℕ)).obj
        (ActualMappedResolution.complex (moduleForget Y Λ) I) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (forgetSectionsIso Y Λ).app (I.cocomplex.X n))
    (fun _ _ _ ↦ rfl)

/-- The actual map from derived module sections to derived additive sections:
compare the mapped source resolution to an additive injective resolution by injective lifts. -/
def derivedForgetMap (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (n : ℕ) :
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj
        (((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n).obj F) ⟶
      ((abSections Y).rightDerived n).obj ((moduleForget Y Λ).obj F) :=
  let I := injectiveResolution F
  let J := injectiveResolution ((moduleForget Y Λ).obj F)
  (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
      (I.isoRightDerivedObj (AmbientAssociatedSheaf.sections (X := Y) Λ) n).hom ≫
    (forgetHomologyIso Λ
      (((AmbientAssociatedSheaf.sections (X := Y) Λ).mapHomologicalComplex (up ℕ)).obj I.cocomplex) n).hom ≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (up ℕ) n).map
      ((sectionsComplexIso Y Λ I).hom ≫
        ((abSections Y).mapHomologicalComplex (up ℕ)).map
          (ActualMappedResolution.map (moduleForget Y Λ) I J)) ≫
    (J.isoRightDerivedObj (abSections Y) n).inv

/-- Underlying additive sheaves of injective module sheaves are sections-acyclic.
Consequently the specified comparison, rather than an arbitrary iso, is invertible. -/
instance derivedForgetMap_isIso (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (n : ℕ) :
    IsIso (derivedForgetMap Y Λ F n) := sorry

/-- The actual derived module-sections/Ext map before repackaging its scalar compatibility. -/
def moduleToSiteAddMap (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (n : ℕ) :=
  derivedForgetMap Y Λ F n ≫ (abDerivedSectionsExtIso Y ((moduleForget Y Λ).obj F) n).hom

/-- Scalar endomorphisms commute with the specified resolution and Ext comparisons. -/
theorem moduleToSiteAddMap_smul (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (n : ℕ)
    (a : Λ) (x : ((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n).obj F) :
    ((moduleToSiteAddMap Y Λ F n).hom (a • x) : (siteModuleCohomologyModuleFunctor
        (J := Y.smallEtaleTopology) (A := Λ) n).obj F) =
      siteModuleCohomologySMul n F a ((moduleToSiteAddMap Y Λ F n).hom x) := sorry

/-- The canonical comparison to the exact existing site-Ext cohomology API. -/
def moduleToSiteMap (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (n : ℕ) :
    ((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n).obj F ⟶
      (siteModuleCohomologyModuleFunctor (J := Y.smallEtaleTopology) (A := Λ) n).obj F :=
  ModuleCat.ofHom
    { toFun := (moduleToSiteAddMap Y Λ F n).hom
      map_add' := (moduleToSiteAddMap Y Λ F n).hom.map_add
      map_smul' := moduleToSiteAddMap_smul Y Λ F n }

/-- The linear comparison is invertible because its specified underlying additive map is. -/
instance moduleToSiteMap_isIso (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (n : ℕ) :
    IsIso (moduleToSiteMap Y Λ F n) := by
  haveI : IsIso ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
      (moduleToSiteMap Y Λ F n)) :=
    show IsIso (moduleToSiteAddMap Y Λ F n) from by
      dsimp only [moduleToSiteAddMap]
      infer_instance
  exact isIso_of_reflects_iso _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})

/-- The actual module-valued derived-sections/site-Ext isomorphism. -/
def moduleToSiteIso (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (n : ℕ) :=
  @asIso _ _ _ _ (moduleToSiteMap Y Λ F n) (moduleToSiteMap_isIso Y Λ F n)

/-- The specified resolution/Ext comparison is natural in coefficient sheaf maps. -/
theorem moduleToSiteMap_naturality
    {F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (f : F ⟶ G) (n : ℕ) :
    ((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n).map f ≫ moduleToSiteMap Y Λ G n =
      moduleToSiteMap Y Λ F n ≫
        (siteModuleCohomologyModuleFunctor (J := Y.smallEtaleTopology) (A := Λ) n).map f := sorry

/-- The actual natural identification of derived module sections with the current site-Ext API. -/
def moduleToSiteNatIso (n : ℕ) :
    (AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n ≅
      siteModuleCohomologyModuleFunctor (J := Y.smallEtaleTopology) (A := Λ) n :=
  NatIso.ofComponents (fun F ↦ moduleToSiteIso Y Λ F n) (fun f ↦ moduleToSiteMap_naturality Y Λ f n)

/-! The following maps expose the canonical colimit comparison attached to the
specified derived comparison.  The only data used is `colimit.post` followed
by the already fixed coefficient comparison; no auxiliary choice of a
resolution or of an inverse is made here. -/

variable {I : Type w} [SmallCategory I]
set_option backward.isDefEq.respectTransparency false

/-- The canonical comparison from the colimit of derived module sections to
the site cohomology of the colimit coefficient sheaf. -/
def moduleToSiteColimitComparison
    (F : I ⥤ Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [HasColimit F]
    (n : ℕ) [HasColimit (F ⋙ (AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n)] :
    colimit (F ⋙ (AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n) ⟶
      (siteModuleCohomologyModuleFunctor (J := Y.smallEtaleTopology) (A := Λ) n).obj
        (colimit F) :=
  colimit.post F ((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n) ≫
    moduleToSiteMap Y Λ (colimit F) n

@[reassoc (attr := simp)]
theorem ι_moduleToSiteColimitComparison
    (F : I ⥤ Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [HasColimit F]
    (n : ℕ) [HasColimit (F ⋙ (AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n)]
    (j : I) :
    colimit.ι (F ⋙ (AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n) j ≫
        moduleToSiteColimitComparison Y Λ F n =
      ((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n).map (colimit.ι F j) ≫
        moduleToSiteMap Y Λ (colimit F) n := by
  dsimp [moduleToSiteColimitComparison]
  rw [← Category.assoc, colimit.ι_post]

@[reassoc]
theorem moduleToSiteColimitComparison_naturality
    {F G : I ⥤ Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    [HasColimit F] [HasColimit G] (f : F ⟶ G) (n : ℕ)
    [HasColimit (F ⋙ (AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n)]
    [HasColimit (G ⋙ (AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n)] :
    moduleToSiteColimitComparison Y Λ F n ≫
        (siteModuleCohomologyModuleFunctor (J := Y.smallEtaleTopology) (A := Λ) n).map
          (colimMap f) =
      colimMap (Functor.whiskerRight f
        ((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n)) ≫
        moduleToSiteColimitComparison Y Λ G n := by
  apply colimit.hom_ext
  intro j
  dsimp [moduleToSiteColimitComparison]
  simp only [Category.assoc]
  rw [← Category.assoc]
  rw [colimit.ι_post]
  rw [← moduleToSiteMap_naturality]
  rw [← Category.assoc]
  rw [← ((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n).map_comp]
  rw [ι_colimMap_assoc, colimit.ι_post_assoc]
  have hw := ι_colimMap f j
  rw [hw]
  rw [((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n).map_comp]
  simp only [Functor.whiskerRight_app, Category.assoc]

/-- If the derived section functor preserves the given coefficient colimit,
the canonical comparison is an isomorphism. -/
instance moduleToSiteColimitComparison_isIso
    (F : I ⥤ Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [HasColimit F]
    (n : ℕ) [HasColimit (F ⋙ (AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n)]
    [PreservesColimit F ((AmbientAssociatedSheaf.sections (X := Y) Λ).rightDerived n)] :
    IsIso (moduleToSiteColimitComparison Y Λ F n) := by
  dsimp [moduleToSiteColimitComparison]
  infer_instance

end ActualSiteExt

namespace ActualSiteExt.SmallCoefficients

open CategoryTheory.Sheaf.ConstantModule CategoryTheory.Sheaf.ConstantModule.Carrier

variable (Y : Scheme.{u}) (Λ : Type u) [Ring Λ]

/-- The regular coefficient module detects sections, so forgetting scalars
preserves sheaves on the actual large-object small étale site. -/
local instance coefficientForget_hasSheafCompose :
    Y.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) where
  isSheaf P hP :=
    Carrier.underlyingAdditive_isSheaf
      Y.smallEtaleTopology Λ ⟨P, hP⟩

local instance smallAbHasSheafify : HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u} :=
  inferInstance

local instance smallAbHasWeakSheafify :
    HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u} := HasSheafify.isRightAdjoint

local instance smallRingHasSheafify : HasSheafify Y.smallEtaleTopology RingCat.{u} :=
  inferInstance

local instance smallRingHasWeakSheafify :
    HasWeakSheafify Y.smallEtaleTopology RingCat.{u} := HasSheafify.isRightAdjoint

/-- The affine étale dense basis gives the original-coefficient module category
its proved Grothendieck structure and hence actual injective resolutions. -/
local instance rawHasInjectiveResolutions :
    HasInjectiveResolutions (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) := by
  letI : IsGrothendieckAbelian.{u}
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) := inferInstance
  infer_instance

/-- Transport enough injectives through the specified constant-module equivalence,
using the same original section universe. -/
local instance nativeHasInjectiveResolutions :
    HasInjectiveResolutions (SheafOfModules.{u} (ringSheaf Y.smallEtaleTopology Λ)) := by
  letI : IsGrothendieckAbelian.{u}
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) := inferInstance
  let e := coefficientEquivalence.{u + 1, u, u, u} Y.smallEtaleTopology Λ
  letI : e.inverse.IsEquivalence := e.symm.isEquivalence_functor
  letI : EnoughInjectives (SheafOfModules.{u} (ringSheaf Y.smallEtaleTopology Λ)) :=
    EnoughInjectives.of_equivalence e.inverse
  infer_instance

/-- On the actual small étale site (objects in `Type (u + 1)`), this compares
the original `ModuleCat.{u} Λ`-valued derived evaluation with the native cohomology
of its existing constant-module sheafification, in every degree. -/
def nativeCohomologyIso (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (U : Y.Etale) (n : ℕ) :
    ((fixedEvaluation.{u + 1, u, u, u} Y.smallEtaleTopology Λ U).rightDerived n).obj F ≅
      (evaluationRestriction.{u + 1, u, u, u} Y.smallEtaleTopology Λ U).obj
        (SheafOfModules.cohomologyOverObject (ringSheaf Y.smallEtaleTopology Λ)
          (CategoryTheory.Sheaf.toConstantModuleSheaf.{u + 1, u, u, u} F) U n) :=
  (cohomologyComparisonIso.{u + 1, u, u, u} Y.smallEtaleTopology Λ U n).app F

@[reassoc]
theorem nativeCohomologyIso_hom_naturality
    {F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)} (f : F ⟶ G)
    (U : Y.Etale) (n : ℕ) :
    ((fixedEvaluation.{u + 1, u, u, u} Y.smallEtaleTopology Λ U).rightDerived n).map f ≫
        (nativeCohomologyIso Y Λ G U n).hom =
      (nativeCohomologyIso Y Λ F U n).hom ≫
        (evaluationRestriction.{u + 1, u, u, u} Y.smallEtaleTopology Λ U).map
          ((SheafOfModules.cohomologyOverObjectFunctor
            (ringSheaf Y.smallEtaleTopology Λ) U n).map (CategoryTheory.Sheaf.ConstantModule.sheafMap.{u + 1, u, u, u} f)) :=
  (cohomologyComparisonIso.{u + 1, u, u, u} Y.smallEtaleTopology Λ U n).hom.naturality f

/-- The all-degree filtered comparison retains the finite sieve-cofinal cover
hypotheses. No enlargement of the coefficient or module universe is used. -/
theorem cohomologyColimitComparison_isIso
    {I : Type u} [SmallCategory I] [IsFiltered I]
    {B : Set Y.Etale}
    {Cov : ∀ U : Y.Etale, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} U)}
    (hCov : SheafOfModules.CofinalCech.Native.FiniteSieveSystem Y.smallEtaleTopology B Cov)
    (F : I ⥤ Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) [HasColimit F]
    {U : Y.Etale} (hU : U ∈ B) (n : ℕ) :
    IsIso (Carrier.cohomologyColimitComparison Y.smallEtaleTopology Λ F U n) :=
  Carrier.cohomologyColimitComparison_isIso Y.smallEtaleTopology Λ hCov F hU n

end ActualSiteExt.SmallCoefficients
