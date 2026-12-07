module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.FppfEtale.Modules
public import ReasLib.AlgebraicGeometry.GroupoidsOver.HigherDirectImage
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Absolute
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ExactPrecomposition
public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy

/-!
# Canonical comparisons for change from the étale to the fppf topology

The maps are induced by the exact inverse image and its adjunction counit.
Their construction does not use the vanishing or invertibility assertions for
locally quasi-coherent coefficients.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ComplexShape
open scoped Bicategory
open FiberedCategoryOver.Groupoids

noncomputable section


universe u

namespace AlgebraicGeometry.GroupoidsOver.FppfEtale

-- Match the derived-category presentations used by the ringed-site owners.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
  RingedSite.Hom.moduleSectionsEvaluation_additive

/-- A natural transformation into an exact precomposition induces the
corresponding map of total right derived functors, by the source universal property. -/
def exactPrecompositionMap
    {A B C : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [Category* B] [Abelian B] [HasDerivedCategory B]
    [Category* C] [hCab : Abelian C] [hCder : HasDerivedCategory C]
    (U : A ⥤ B) [hUadd : U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (H : A ⥤ C) [hHadd : H.Additive] (G : B ⥤ C) [hGadd : G.Additive]
    [hHderived : (Functor.Homotopy.toDerived H).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    [hGderived : (Functor.Homotopy.toDerived G).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso B (up ℤ))]
    (α : H ⟶ U ⋙ G) :
    Functor.RightDerived.Homotopy.functor H ⟶
      U.mapDerivedCategory ⋙ Functor.RightDerived.Homotopy.functor G := by
  exact Functor.rightDerivedDesc
    (Functor.RightDerived.Homotopy.functor H)
    (Functor.RightDerived.Homotopy.unit H)
    (HomotopyCategory.quasiIso A (up ℤ))
    (U.mapDerivedCategory ⋙ Functor.RightDerived.Homotopy.functor G)
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory α (up ℤ)) DerivedCategory.Qh ≫
      Functor.whiskerRight
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (U ⋙ G)) (up ℤ)).inv
        DerivedCategory.Qh ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (U.mapHomotopyCategory (up ℤ))
        (Functor.RightDerived.Homotopy.unit G) ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight U.mapDerivedCategoryFactorsh.inv
        (Functor.RightDerived.Homotopy.functor G) ≫
      (Functor.associator _ _ _).hom)

variable {S : Scheme.{u}} {X : GroupoidsOver S}

/-- Étale restriction recovers the original coefficient, by the identity on sections. -/
def coefficientRestrictionIso (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) :
    RingedSite.Module.carrierLift (etaleRingedSite X) F ≅
      (etaleFppfHom X).modulePushforward.{u + 1}.obj
        (RingedSite.Module.carrierLift (ringedSite X) (toFppfModule F hF)) :=
  Iso.refl _

/-- The canonical coefficient map from exact topology pullback to the given fppf sheaf. -/
def coefficientCounit (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) :
    (RingedSite.Hom.modulePullback.{u + 1} (etaleFppfHom X)).obj
        (RingedSite.Module.carrierLift (etaleRingedSite X) F) ⟶
      RingedSite.Module.carrierLift (ringedSite X) (toFppfModule F hF) :=
  ((RingedSite.Hom.modulePullbackPushforwardAdjunction.{u + 1}
    (etaleFppfHom X)).homEquiv _ _).symm (coefficientRestrictionIso F hF).hom

/-- The coefficient map is characterized by its adjoint being identity on sections. -/
theorem coefficientCounit_unit (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) :
    (RingedSite.Hom.modulePullbackPushforwardAdjunction.{u + 1}
        (etaleFppfHom X)).unit.app
        (RingedSite.Module.carrierLift (etaleRingedSite X) F) ≫
      (etaleFppfHom X).modulePushforward.{u + 1}.map (coefficientCounit F hF) =
        (coefficientRestrictionIso F hF).hom :=
  ((RingedSite.Hom.modulePullbackPushforwardAdjunction.{u + 1}
    (etaleFppfHom X)).homEquiv _ _).apply_symm_apply _

/-- Global sections commute with restriction along an identity-on-objects topology change. -/
def topologyGlobalSectionsIso {C : Type*} [Category* C]
    {J K : GrothendieckTopology C} (hle : J ≤ K)
    [HasSheafify J AddCommGrpCat.{u + 1}] [HasSheafify K AddCommGrpCat.{u + 1}]
    [HasLimitsOfShape Cᵒᵖ AddCommGrpCat.{u + 1}] :
    GrothendieckTopology.TopologyComparison.pushforward AddCommGrpCat.{u + 1} hle ⋙
        Sheaf.Γ J AddCommGrpCat.{u + 1} ≅ Sheaf.Γ K AddCommGrpCat.{u + 1} :=
  Functor.isoWhiskerLeft _ (Sheaf.ΓNatIsoLim J AddCommGrpCat.{u + 1}) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Iso.refl _) lim ≪≫
    (Sheaf.ΓNatIsoLim K AddCommGrpCat.{u + 1}).symm

/-- Forgetting module structure identifies restriction with the absolute sheaf restriction. -/
def restrictionUnderlyingSheafIso (X : GroupoidsOver S) :
    (etaleFppfHom X).modulePushforward.{u + 1} ⋙
        SheafOfModules.toSheaf (etaleRingedSite X).structureSheaf ≅
      SheafOfModules.toSheaf (ringedSite X).structureSheaf ⋙
        GrothendieckTopology.TopologyComparison.pushforward AddCommGrpCat.{u + 1}
          (etaleTopology_le_fppfTopology X) :=
  NatIso.ofComponents
    (fun F ↦ (fullyFaithfulSheafToPresheaf X.etaleTopology
      AddCommGrpCat.{u + 1}).preimageIso (Iso.refl _))
    (by intro F G f; ext U x; rfl)

/-- Restriction leaves the additive global-sections diagram unchanged. -/
def restrictionGlobalSectionsIso (X : GroupoidsOver S) :
    (etaleFppfHom X).modulePushforward.{u + 1} ⋙
        RingedSite.Hom.moduleGlobalSectionsAdditiveFunctor.{u + 1} (etaleRingedSite X) ≅
      RingedSite.Hom.moduleGlobalSectionsAdditiveFunctor.{u + 1} (ringedSite X) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictionUnderlyingSheafIso X)
      (Sheaf.Γ X.etaleTopology AddCommGrpCat.{u + 1}) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (topologyGlobalSectionsIso (etaleTopology_le_fppfTopology X))

/-- Restriction leaves sections over an object unchanged. -/
def restrictionSectionsIso (X : GroupoidsOver S) (x : X.total) :
    (etaleFppfHom X).modulePushforward.{u + 1} ⋙
        SheafOfModules.evaluation.{u + 1} (etaleRingedSite X).structureSheaf (op x) ≅
      SheafOfModules.evaluation.{u + 1} (ringedSite X).structureSheaf (op x) :=
  Iso.refl _

/-- Canonical comparison before specializing the coefficient: exact topology pullback
followed by derived global sections. -/
def derivedGlobalSectionsPullbackMap (X : GroupoidsOver S) :=
  let L := RingedSite.Hom.modulePullback.{u + 1} (etaleFppfHom X)
  letI : PreservesFiniteLimits L := (epsilonPullback_exact X).1
  letI : PreservesFiniteColimits L := (epsilonPullback_exact X).2
  exactPrecompositionMap L
    (RingedSite.Hom.moduleGlobalSectionsAdditiveFunctor.{u + 1} (etaleRingedSite X))
    (RingedSite.Hom.moduleGlobalSectionsAdditiveFunctor.{u + 1} (ringedSite X))
    (Functor.whiskerRight
        (RingedSite.Hom.modulePullbackPushforwardAdjunction.{u + 1}
          (etaleFppfHom X)).unit
        (RingedSite.Hom.moduleGlobalSectionsAdditiveFunctor.{u + 1} (etaleRingedSite X)) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft L (restrictionGlobalSectionsIso X).hom)

/-- Canonical comparison before specializing the coefficient, for sections over `x`. -/
def derivedSectionsPullbackMap (X : GroupoidsOver S) (x : X.total) :=
  letI : (SheafOfModules.evaluation.{u + 1}
      (etaleRingedSite X).structureSheaf (op x)).Additive :=
    RingedSite.Hom.moduleSectionsEvaluation_additive.{u + 1} (etaleRingedSite X) x
  letI : (SheafOfModules.evaluation.{u + 1}
      (ringedSite X).structureSheaf (op x)).Additive :=
    RingedSite.Hom.moduleSectionsEvaluation_additive.{u + 1} (ringedSite X) x
  let L := RingedSite.Hom.modulePullback.{u + 1} (etaleFppfHom X)
  letI : PreservesFiniteLimits L := (epsilonPullback_exact X).1
  letI : PreservesFiniteColimits L := (epsilonPullback_exact X).2
  exactPrecompositionMap
    (C := ModuleCat.{u + 1} ((etaleRingedSite X).structureSheaf.obj.obj (op x)))
    (hCab := ModuleCat.abelian)
    (hCder := ModuleCat.hasDerivedCategory ((etaleRingedSite X).structureSheaf.obj.obj (op x))) L
    (SheafOfModules.evaluation.{u + 1} (etaleRingedSite X).structureSheaf (op x))
    (SheafOfModules.evaluation.{u + 1} (ringedSite X).structureSheaf (op x))
    (hHadd := RingedSite.Hom.moduleSectionsEvaluation_additive.{u + 1} (etaleRingedSite X) x)
    (hGadd := RingedSite.Hom.moduleSectionsEvaluation_additive.{u + 1} (ringedSite X) x)
    (hHderived := RingedSite.Hom.moduleSectionsToDerived_hasRightDerivedFunctor.{u + 1}
      (etaleRingedSite X) x)
    (hGderived := RingedSite.Hom.moduleSectionsToDerived_hasRightDerivedFunctor.{u + 1}
      (ringedSite X) x)
    (Functor.whiskerRight
        (RingedSite.Hom.modulePullbackPushforwardAdjunction.{u + 1}
          (etaleFppfHom X)).unit
        (SheafOfModules.evaluation.{u + 1} (etaleRingedSite X).structureSheaf (op x)) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft L (restrictionSectionsIso X x).hom)

/-- The canonical map from the derived pullback of the degree-zero coefficient to
its fppf realization. The inverse of a derived invertibility theorem is not used. -/
def singleCoefficientCounit (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) :=
  let L := RingedSite.Hom.modulePullback.{u + 1} (etaleFppfHom X)
  letI : PreservesFiniteLimits L := (epsilonPullback_exact X).1
  letI : PreservesFiniteColimits L := (epsilonPullback_exact X).2
  (L.mapDerivedCategoryFactors.app
      ((HomologicalComplex.single _ (up ℤ) 0).obj
        (RingedSite.Module.carrierLift (etaleRingedSite X) F))).hom ≫
    DerivedCategory.Q.map
      ((HomologicalComplex.singleMapHomologicalComplex L (up ℤ) 0).hom.app
        (RingedSite.Module.carrierLift (etaleRingedSite X) F)) ≫
    DerivedCategory.Q.map
      ((HomologicalComplex.single _ (up ℤ) 0).map (coefficientCounit F hF))

/-- The canonical étale-to-fppf comparison on derived global sections. -/
def derivedGlobalSections_comparison (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) :=
  (derivedGlobalSectionsPullbackMap X).app
      (RingedSite.Module.singleDerived.{u + 1} (etaleRingedSite X)
        (RingedSite.Module.carrierLift (etaleRingedSite X) F)) ≫
    (RingedSite.Hom.moduleGlobalSectionsDerived.{u + 1} (ringedSite X)).map
      (singleCoefficientCounit F hF)

/-- The canonical étale-to-fppf comparison on derived sections over an object. -/
def derivedSections_comparison (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) (x : X.total) :=
  (derivedSectionsPullbackMap X x).app
      (RingedSite.Module.singleDerived.{u + 1} (etaleRingedSite X)
        (RingedSite.Module.carrierLift (etaleRingedSite X) F)) ≫
    (RingedSite.Hom.moduleSectionsDerived.{u + 1} (ringedSite X) x).map
      (singleCoefficientCounit F hF)

/-- The induced comparison on global cohomology. -/
def cohomology_comparison (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) (p : ℕ) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (p : ℤ)).map
    (derivedGlobalSections_comparison F hF)

/-- The induced comparison on objectwise cohomology, with module structure forgotten. -/
def cohomologyAt_comparison (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) (p : ℕ) (x : X.total) :=
  (forget₂ (ModuleCat.{u + 1} ((ringedSite X).structureSheaf.obj.obj (op x)))
      AddCommGrpCat.{u + 1}).map
    ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} ((ringedSite X).structureSheaf.obj.obj (op x))) (p : ℤ)).map
      (derivedSections_comparison F hF x))

section HigherDirectImageComparisons

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/-- Exactness of the existing absolute topology-pullback owner on abelian sheaves. -/
def abelianTopologyPullbackExact (X : GroupoidsOver S) :
    Sheaf X.etaleTopology AddCommGrpCat.{u + 1} ⥤ₑ
      Sheaf X.fppfTopology AddCommGrpCat.{u + 1} := by
  letI : Functor.IsContinuous (𝟭 X.total) X.etaleTopology X.fppfTopology :=
    Functor.id_isContinuous_of_le (etaleTopology_le_fppfTopology X)
  let e : (𝟭 X.total).op.lan ≅ 𝟭 (X.totalᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :=
    ((𝟭 X.total).op.lanAdjunction AddCommGrpCat.{u + 1}).leftAdjointUniq Adjunction.id
  letI : PreservesFiniteLimits
      ((𝟭 X.total).op.lan : (X.totalᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ _) :=
    preservesFiniteLimits_of_natIso e.symm
  let L := GrothendieckTopology.TopologyComparison.pullback AddCommGrpCat.{u + 1}
    (etaleTopology_le_fppfTopology X)
  letI : PreservesFiniteLimits L := by
    dsimp [L, GrothendieckTopology.TopologyComparison.pullback]
    infer_instance
  letI : L.IsLeftAdjoint :=
    (GrothendieckTopology.TopologyComparison.adjunction AddCommGrpCat.{u + 1}
      (etaleTopology_le_fppfTopology X)).isLeftAdjoint
  exact ⟨L, ⟨(show PreservesFiniteLimits L from inferInstance),
    (show PreservesFiniteColimits L from inferInstance)⟩⟩

/-- Restriction commutes with a fixed right Kan extension, independently of the topologies. -/
def topologyRestrictionPushforwardIso {C D A : Type*}
    [Category* C] [Category* D] [Category* A]
    (G : C ⥤ D) {J₁ K₁ : GrothendieckTopology C} {J₂ K₂ : GrothendieckTopology D}
    (h₁ : J₁ ≤ K₁) (h₂ : J₂ ≤ K₂)
    [hJ : G.IsCocontinuous J₁ J₂] [hK : G.IsCocontinuous K₁ K₂]
    [hRan : ∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension F] :
    GrothendieckTopology.TopologyComparison.pushforward A h₁ ⋙
        G.sheafPushforwardCocontinuous A J₁ J₂ ≅
      G.sheafPushforwardCocontinuous A K₁ K₂ ⋙
        GrothendieckTopology.TopologyComparison.pushforward A h₂ :=
  NatIso.ofComponents
    (fun F ↦ (fullyFaithfulSheafToPresheaf J₂ A).preimageIso (Iso.refl _))
    (by
      intro F H φ
      apply (sheafToPresheaf J₂ A).map_injective
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      simp only [Category.comp_id, Category.id_comp]
      rfl)

/-- The Ran used for abelian direct image exists by completeness, with no
unproved existence certificate required. -/
theorem abelianPushforward_pointwiseRightKanExtension {Y : GroupoidsOver S} (f : X ⟶ Y)
    (P : X.totalᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (toCartesianBasedFunctor f).toFunctor.op.HasPointwiseRightKanExtension P := by
  intro y
  exact HasLimitsOfShape.has_limit _

/-- Direct image commutes with topology restriction: both are the same right Kan extension. -/
def restrictionPushforwardIso {Y : GroupoidsOver S} (f : X ⟶ Y) :
    GrothendieckTopology.TopologyComparison.pushforward AddCommGrpCat.{u + 1}
        (etaleTopology_le_fppfTopology X) ⋙ abelianPushforward f .etale ≅
      abelianPushforward f .fppf ⋙
        GrothendieckTopology.TopologyComparison.pushforward AddCommGrpCat.{u + 1}
          (etaleTopology_le_fppfTopology Y) :=
  topologyRestrictionPushforwardIso (A := AddCommGrpCat.{u + 1})
    (J₁ := X.etaleTopology) (K₁ := X.fppfTopology)
    (J₂ := Y.etaleTopology) (K₂ := Y.fppfTopology)
    (toCartesianBasedFunctor f).toFunctor
    (etaleTopology_le_fppfTopology X) (etaleTopology_le_fppfTopology Y)
    (hJ := toCartesianBasedFunctor_isCocontinuous_etale f)
    (hK := CartesianBasedFunctor.inheritedTopology.isCocontinuous
      (toCartesianBasedFunctor f) (StandardTopology.fppf.overTopology S))
    (hRan := abelianPushforward_pointwiseRightKanExtension f)

/-- The ordinary comparison is the mate of the identity-on-presheaves restriction square. -/
def pushforwardTopologyComparison {Y : GroupoidsOver S} (f : X ⟶ Y) :
    abelianPushforward f .etale ⋙ (abelianTopologyPullbackExact Y).obj ⟶
      (abelianTopologyPullbackExact X).obj ⋙ abelianPushforward f .fppf :=
  ((mateEquiv
    (GrothendieckTopology.TopologyComparison.adjunction AddCommGrpCat.{u + 1}
      (etaleTopology_le_fppfTopology X))
    (GrothendieckTopology.TopologyComparison.adjunction AddCommGrpCat.{u + 1}
      (etaleTopology_le_fppfTopology Y))).symm
    (TwoSquare.mk _ _ _ _ (restrictionPushforwardIso f).hom)).natTrans

/-- The additive coefficient counit uses the identity of the two underlying presheaves. -/
def abelianCoefficientCounit (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf) :
    (abelianTopologyPullbackExact X).obj.obj (etaleAbelianSheaf F) ⟶
      fppfAbelianSheaf F hF :=
  ((GrothendieckTopology.TopologyComparison.adjunction AddCommGrpCat.{u + 1}
    (etaleTopology_le_fppfTopology X)).homEquiv _ _).symm (𝟙 _)

/-- The canonical comparison from fppf sheafification of the étale higher direct image
into the fppf higher direct image. It derives the ordinary mate and then applies the
coefficient counit; it does not choose an isomorphism of the resulting objects. -/
def higherDirectImage_comparison (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf)
    {Y : GroupoidsOver S} (f : X ⟶ Y) (i : ℕ) :=
  letI : (abelianPushforward f .etale).Additive := abelianPushforward_additive f .etale
  letI : (abelianPushforward f .fppf).Additive := abelianPushforward_additive f .fppf
  let L := (abelianTopologyPullbackExact X).obj
  let M := (abelianTopologyPullbackExact Y).obj
  letI : PreservesFiniteLimits L := (abelianTopologyPullbackExact X).property.1
  letI : PreservesFiniteColimits L := (abelianTopologyPullbackExact X).property.2
  letI : L.Additive := ExactFunctor.additive (abelianTopologyPullbackExact X)
  letI : L.PreservesHomology := Functor.preservesHomologyOfExact L
  letI : PreservesFiniteLimits M := (abelianTopologyPullbackExact Y).property.1
  letI : PreservesFiniteColimits M := (abelianTopologyPullbackExact Y).property.2
  letI : M.Additive := ExactFunctor.additive (abelianTopologyPullbackExact Y)
  letI : M.PreservesHomology := Functor.preservesHomologyOfExact M
  (Functor.RightDerived.postcompObjIso (abelianPushforward f .etale) M i
      (etaleAbelianSheaf F)).inv ≫
    (NatTrans.rightDerived (pushforwardTopologyComparison f) i).app (etaleAbelianSheaf F) ≫
    Functor.RightDerived.precompExactComparisonApp L (abelianPushforward f .fppf) i
      (etaleAbelianSheaf F) ≫
    (higherDirectImageFunctor f .fppf i).map (abelianCoefficientCounit F hF)

end HigherDirectImageComparisons

attribute [local instance 2000] Preadditive.preadditiveHasZeroMorphisms

/-- The inverse-image restriction square is identity on the underlying module presheaves. -/
def restrictionInverseImageIso {Z : GroupoidsOver S} (g : Z ⟶ X) :
    (etaleFppfHom X).modulePushforward.{u + 1} ⋙
        (SheafOfModules.pushforward.{u + 1} (etaleSiteHom_structureSheafMap g)) ≅
      associatedModuleInverseImage g .fppf ⋙
        (etaleFppfHom Z).modulePushforward.{u + 1} :=
  NatIso.ofComponents (fun F ↦ Iso.refl _)
    (by intro F G f; ext U x; rfl)

/-- The canonical topology-pullback comparison for inverse image is the mate of restriction. -/
def inverseImageTopologyComparison {Z : GroupoidsOver S} (g : Z ⟶ X) :
    (SheafOfModules.pushforward.{u + 1} (etaleSiteHom_structureSheafMap g)) ⋙
        RingedSite.Hom.modulePullback.{u + 1} (etaleFppfHom Z) ⟶
      RingedSite.Hom.modulePullback.{u + 1} (etaleFppfHom X) ⋙
        associatedModuleInverseImage g .fppf :=
  ((mateEquiv
    (RingedSite.Hom.modulePullbackPushforwardAdjunction.{u + 1} (etaleFppfHom X))
    (RingedSite.Hom.modulePullbackPushforwardAdjunction.{u + 1} (etaleFppfHom Z))).symm
    (TwoSquare.mk _ _ _ _ (restrictionInverseImageIso g).hom)).natTrans

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison from derived étale inverse image followed by topology
pullback to the fppf derived inverse image of the original coefficient. Only the
actual cochain-level mate and the coefficient counit are localized. -/
def derivedPullback_comparison (F : etaleModules X)
    (hF : Presheaf.IsSheaf X.fppfTopology F.val.presheaf)
    {Z : GroupoidsOver S} (g : Z ⟶ X) :=
  let E := (SheafOfModules.pushforward.{u + 1} (etaleSiteHom_structureSheafMap g))
  let P : RingedSite.ModuleCat.{u + 1} (ringedSite X) ⥤
      RingedSite.ModuleCat.{u + 1} (ringedSite Z) := associatedModuleInverseImage g .fppf
  let L := RingedSite.Hom.modulePullback.{u + 1} (etaleFppfHom Z)
  let L₀ := RingedSite.Hom.modulePullback.{u + 1} (etaleFppfHom X)
  letI : PreservesFiniteLimits P := associatedModuleInverseImage_preservesFiniteLimits g .fppf
  letI : PreservesFiniteColimits P := associatedModuleInverseImage_preservesFiniteColimits g .fppf
  letI : P.Additive := Functor.additive_of_leftExact_or_rightExact P
    (Or.inl (associatedModuleInverseImage_preservesFiniteLimits g .fppf))
  letI : E.Additive := ExactFunctor.additive (etaleInverseImageExact g)
  letI : PreservesFiniteLimits E := (etaleInverseImage_exact g).1
  letI : PreservesFiniteColimits E := (etaleInverseImage_exact g).2
  letI : PreservesFiniteLimits L := (epsilonPullback_exact Z).1
  letI : PreservesFiniteColimits L := (epsilonPullback_exact Z).2
  letI : PreservesFiniteLimits L₀ := (epsilonPullback_exact X).1
  letI : PreservesFiniteColimits L₀ := (epsilonPullback_exact X).2
  letI : L.Additive := RingedSite.Hom.modulePullback_additive (etaleFppfHom Z)
  letI : L₀.Additive := RingedSite.Hom.modulePullback_additive (etaleFppfHom X)
  letI : L₀.PreservesZeroMorphisms := ⟨fun _ _ ↦ L₀.mapAddHom.map_zero⟩
  letI : P.PreservesZeroMorphisms := ⟨fun _ _ ↦ P.mapAddHom.map_zero⟩
  letI : (L₀ ⋙ P).PreservesZeroMorphisms := by
    constructor
    intro A B
    change P.map (L₀.map (0 : A ⟶ B)) = 0
    rw [L₀.map_zero]
    exact P.map_zero _ _
  letI : (E ⋙ L).PreservesZeroMorphisms := inferInstance
  let α : E ⋙ L ⟶ L₀ ⋙ P := inverseImageTopologyComparison g
  let M := RingedSite.Module.carrierLift (etaleRingedSite X) F
  let K := (HomologicalComplex.single _ (up ℤ) 0).obj M
  let N := RingedSite.Module.carrierLift (ringedSite X) (toFppfModule F hF)
  L.mapDerivedCategory.map (E.mapDerivedCategoryFactors.app K).hom ≫
    (L.mapDerivedCategoryFactors.app ((E.mapHomologicalComplex (up ℤ)).obj K)).hom ≫
    DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex α (up ℤ)).app K) ≫
    DerivedCategory.Q.map
      ((P.mapHomologicalComplex (up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex L₀ (up ℤ) 0).hom.app M ≫
          (HomologicalComplex.single _ (up ℤ) 0).map (coefficientCounit F hF))) ≫
    (P.mapDerivedCategoryFactors.app ((HomologicalComplex.single _ (up ℤ) 0).obj N)).inv

end AlgebraicGeometry.GroupoidsOver.FppfEtale
