module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ArithmeticGeometricTrace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricCompactSupportBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CurveCompactificationRefinement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteHigherEquivariance
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualSitePairing
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace ActualLambdaEndpoint

/-- Underlying additive groups preserve the limits and filtered colimits
in the plus construction, hence preserve sheafification. -/
theorem extensionForgetPreservesSheafification (Λ : Type (u + 1)) [Ring Λ]
    (Y : Scheme.{u}) :
    Y.smallEtaleTopology.PreservesSheafification
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) := by
  -- Covers are closed under intersection and contain the maximal sieve.
  letI (V : Y.Etale) : IsCofiltered (Y.smallEtaleTopology.Cover V) :=
    isCofiltered_of_semilatticeInf_nonempty _
  letI (V : Y.Etale) : IsFiltered (Y.smallEtaleTopology.Cover V)ᵒᵖ :=
    isFiltered_op_of_isCofiltered _
  letI (J : MulticospanShape.{u + 1, u + 1}) :
      HasLimitsOfShape (WalkingMulticospan J) (ModuleCat.{u + 1} Λ) :=
    ModuleCat.hasLimitsOfShape
  letI (J : MulticospanShape.{u + 1, u + 1}) :
      HasLimitsOfShape (WalkingMulticospan J) AddCommGrpCat.{u + 1} :=
    AddCommGrpCat.hasLimitsOfShape
  letI (V : Y.Etale) : PreservesColimitsOfShape (Y.smallEtaleTopology.Cover V)ᵒᵖ
      (forget (ModuleCat.{u + 1} Λ)) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  exact GrothendieckTopology.instPreservesSheafification Y.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})

section ForgetExtension
variable (Λ : Type (u + 1)) [CommRing Λ]
variable {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
variable [HasWeakSheafify U.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
-- Use the supplied sheafification certificate before searching for adjoints.
local instance : HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  HasSheafify.isRightAdjoint
variable [U.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]
variable [Y.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]
variable [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ, (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j).op.HasLeftKanExtension F]

/-- The scalar-forgetting comparison is the additive adjoint transpose of
the ACTUAL module extension-by-zero unit. -/
def extensionForgetMap (F : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (etaleExtensionByZero j AddCommGrpCat.{u + 1}).obj ((ActualSiteExt.moduleForget U Λ).obj F) ⟶
    (ActualSiteExt.moduleForget Y Λ).obj ((etaleExtensionByZero j (ModuleCat.{u + 1} Λ)).obj F) :=
  ((etaleExtensionByZero_adjunction j AddCommGrpCat.{u + 1}).homEquiv _ _).symm
    ((ActualSiteExt.moduleForget U Λ).map
      ((etaleExtensionByZero_adjunction j (ModuleCat.{u + 1} Λ)).unit.app F))

/-- Construct both directions from the Kan-extension and sheafification
comparisons, independently of invertibility of `extensionForgetMap`. -/
def extensionForgetIso (F : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (etaleExtensionByZero j AddCommGrpCat.{u + 1}).obj ((ActualSiteExt.moduleForget U Λ).obj F) ≅
    (ActualSiteExt.moduleForget Y Λ).obj ((etaleExtensionByZero j (ModuleCat.{u + 1} Λ)).obj F) := by
  letI := extensionForgetPreservesSheafification Λ Y
  -- Compute Kan extensions pointwise, using the existing preservation of colimits.
  letI (V : Y.Etaleᵒᵖ) : Small.{u + 1} (CostructuredArrow (etaleRestriction j).op V) :=
    small_self _
  letI (V : Y.Etaleᵒᵖ) :
      HasColimitsOfShape (CostructuredArrow (etaleRestriction j).op V) AddCommGrpCat.{u + 1} :=
    AddCommGrpCat.hasColimitsOfShape
  letI (V : Y.Etaleᵒᵖ) :
      HasColimitsOfShape (CostructuredArrow (etaleRestriction j).op V) (ModuleCat.{u + 1} Λ) :=
    ModuleCat.hasColimitsOfShape Λ _
  letI (V : Y.Etaleᵒᵖ) :
      PreservesColimitsOfShape (CostructuredArrow (etaleRestriction j).op V)
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) :=
    ModuleCat.forget₂PreservesColimitsOfShape Λ _
  letI (G : U.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ) :
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).PreservesLeftKanExtension
        G (etaleRestriction j).op := by
    letI : (etaleRestriction j).op.HasPointwiseLeftKanExtension G := fun _ =>
      HasColimitsOfShape.has_colimit _
    letI : (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).PreservesPointwiseLeftKanExtension
        G (etaleRestriction j).op := fun V =>
      letI : PreservesColimit (CostructuredArrow.proj (etaleRestriction j).op V ⋙ G)
          (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) :=
        PreservesColimitsOfShape.preservesColimit
      Functor.preservesPointwiseLeftKanExtensionAtOfPreservesColimit _ _ _ V
    exact Functor.preservesPointwiseLKEOfHasPointwiseAndPreservesPointwise _ _ _
  exact ((Functor.sheafPullback.compSheafComposeIso (etaleRestriction j)
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})
    U.smallEtaleTopology Y.smallEtaleTopology).app F).symm

omit [HasWeakSheafify U.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u + 1}] in
/-- The constructed comparison agrees with the transpose of the module unit. -/
theorem extensionForgetIso_hom (F : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (extensionForgetIso Λ j F).hom = extensionForgetMap Λ j F := sorry

/-- The specified mate is invertible by compatibility with the constructed iso. -/
instance extensionForgetMap_isIso (F : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    IsIso (extensionForgetMap Λ j F) := by
  rw [← extensionForgetIso_hom Λ j F]
  infer_instance

end ForgetExtension

section ScalarAssociated
variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable {Y : Scheme.{u}} [ConnectedSpace Y] (xbar : GeometricPoint Y)
local instance : LocallySmall.{u} Y.Etale := CategoryTheory.locallySmall_self _
variable [Y.smallEtaleTopology.HasSheafCompose (ActualFiniteCoefficient.modules Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U)
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory)

def scalarRepresentation :
    (finiteTypeDiscreteModule (ActualRootsModule.Coeff.{u} (Nat.card Λ))
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory :=
  ⟨⟨((ActualFiniteCoefficient.modules Λ).mapAction (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).obj M.obj.obj,
      by sorry⟩, by sorry⟩

def finiteScalarSheaf :
    (Sheaf.finiteTypeLocallyConstantModule Y.smallEtaleTopology
      (ActualRootsModule.Coeff.{u} (Nat.card Λ))).FullSubcategory :=
  ⟨(ActualFiniteCoefficient.sheaves Λ Y).obj ((associatedSheafFunctor Λ xbar).obj M), by
    -- Local instance justification (defeq pin): expose the finite local system carried by the published inverse.
    letI : Sheaf.IsFiniteTypeLocallyConstantModule ((associatedSheafFunctor Λ xbar).obj M) :=
      ((finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ xbar).inverse.obj M).property
    exact ActualFiniteCoefficient.sheaves_finiteLocallyConstant Λ Y _⟩

instance modules_pointColimits : PreservesFilteredColimitsOfSize.{u, u}
    (ActualFiniteCoefficient.modules Λ : ModuleCat.{u + 1} Λ ⥤
      ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ))) := sorry

/-- The scalar-change stalk map is the filtered-colimit comparison followed
by the PUBLISHED concrete counit. -/
def scalarStalkIso :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (finiteScalarSheaf Λ xbar M).obj ≅ (scalarRepresentation Λ xbar M).obj.obj.V :=
  ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).presheafFiberCompIso
      (ActualFiniteCoefficient.modules Λ : ModuleCat.{u + 1} Λ ⥤
        ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))).app
      ((associatedSheafFunctor Λ xbar).obj M).obj ≪≫
    (ActualFiniteCoefficient.modules Λ).mapIso (ModuleSheafInverse.counitLinearEquiv xbar Λ M).toModuleIso

def scalarStalkRepresentationIso :
    (finiteTypeLocallyConstantModuleToFinitePi1LambdaModules
      (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj (finiteScalarSheaf Λ xbar M) ≅
    scalarRepresentation Λ xbar M :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (Action.mkIso (scalarStalkIso Λ xbar M) (fun _ ↦ sorry)))

/-- Scalar restriction of the associated sheaf is identified through its
actual stalk map and the existing unit, with no chosen equivalence package. -/
def associatedScalarIso :
    (ActualFiniteCoefficient.sheaves Λ Y).obj ((associatedSheafFunctor Λ xbar).obj M) ≅
    (associatedSheafFunctor (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (scalarRepresentation Λ xbar M) :=
  (Sheaf.finiteTypeLocallyConstantModule Y.smallEtaleTopology
    (ActualRootsModule.Coeff.{u} (Nat.card Λ))).ι.mapIso
      (((finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules
        (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).unitIso.app (finiteScalarSheaf Λ xbar M)) ≪≫
      (finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules
        (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).inverse.mapIso
          (scalarStalkRepresentationIso Λ xbar M))

end ScalarAssociated
end ActualLambdaEndpoint
