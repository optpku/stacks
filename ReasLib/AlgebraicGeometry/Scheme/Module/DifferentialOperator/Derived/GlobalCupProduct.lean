module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.RelativeCupProduct

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kunneth

-- Keep the canonical source and scalar localization presentations during derived inference.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
attribute [local instance] _root_.ModuleCat.hasDerivedCategory

/-- A realization of derived global sections for coefficient-module complexes on a scheme,
valued in the derived category of modules over its ring of global functions. -/
abbrev CoefficientGlobalSections (S : Scheme.{u}) :=
  CoefficientDerived (𝟙 S) ⥤ DerivedCategory (ModuleCat.{u} (Scheme.globalSectionsRing S))

/-- The scalar map from global functions to the top sections of the identity inverse-image
coefficient sheaf. It is the unit of inverse image/direct image, evaluated on the top open. -/
noncomputable def coefficientGlobalSectionsScalarMap (S : Scheme.{u}) :
    Scheme.globalSectionsRing S →+*
      (RingedSpace.DeRham.coefficients
        (𝟙 S.toRingedSpace : S.toRingedSpace ⟶ S.toRingedSpace)).obj.obj (Opposite.op ⊤) :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    (𝟙 S.toRingedSpace : S.toRingedSpace ⟶ S.toRingedSpace).hom.base).unit.app S.sheaf).hom.app (Opposite.op ⊤)).hom

/-- Actual derived global sections of coefficient modules. Sections on the top open are
right derived using the ringed-site owner, then scalars are restricted along the identity
inverse-image unit. No equivalence of the category of all module sheaves is asserted. -/
noncomputable def coefficientDerivedGlobalSections (S : Scheme.{u}) :
    CoefficientGlobalSections S :=
  RingedSite.Hom.moduleSectionsDerived.{u} (coefficientSite (𝟙 S)) ⊤ ⋙
    ModuleCat.derivedRestrictionOfScalars
      (S := (RingedSpace.DeRham.coefficients
        (𝟙 S.toRingedSpace : S.toRingedSpace ⟶ S.toRingedSpace)).obj.obj (Opposite.op ⊤))
      (coefficientGlobalSectionsScalarMap S)

/-- Ordinary coefficient sections with their prescribed action of global functions. -/
noncomputable abbrev coefficientOrdinaryGlobalSections (S : Scheme.{u}) :=
  SheafOfModules.evaluation.{u} (coefficientSite (𝟙 S)).structureSheaf (Opposite.op ⊤) ⋙
    ModuleCat.restrictScalars (coefficientGlobalSectionsScalarMap S)

instance coefficientTopSections_additive (S : Scheme.{u}) :
    (SheafOfModules.evaluation.{u} (coefficientSite (𝟙 S)).structureSheaf
      (Opposite.op ⊤)).Additive :=
  RingedSite.Hom.moduleSectionsEvaluation_additive (coefficientSite (𝟙 S)) ⊤

instance coefficientOrdinaryGlobalSections_additive (S : Scheme.{u}) :
    (coefficientOrdinaryGlobalSections S).Additive := by
  unfold coefficientOrdinaryGlobalSections
  infer_instance

/-- The same scalar action on compatible coefficient sections, using the explicit
restriction inverse to evaluation at the terminal open. -/
noncomputable def coefficientCompatibleScalarMap (S : Scheme.{u}) :
    Scheme.globalSectionsRing S →+* DeRham.coefficientRing (𝟙 S) :=
  (DeRham.coefficientTopRingIso (𝟙 S)).inv.hom.comp (coefficientGlobalSectionsScalarMap S)

/-- Evaluation on the terminal open recovers exactly the inverse-image unit scalar map. -/
@[simp]
theorem coefficientCompatibleScalarMap_top (S : Scheme.{u}) :
    (DeRham.coefficientTopRingMap (𝟙 S)).comp (coefficientCompatibleScalarMap S) =
      coefficientGlobalSectionsScalarMap S := by
  ext r
  change ((DeRham.coefficientTopRingIso (𝟙 S)).inv ≫
    (DeRham.coefficientTopRingIso (𝟙 S)).hom).hom
      (coefficientGlobalSectionsScalarMap S r) = _
  rw [Iso.inv_hom_id]
  rfl

/-- Compatible ordinary sections and terminal-open sections have the same prescribed
scalar action. The forward map evaluates a compatible family at the terminal open. -/
noncomputable def coefficientOrdinaryCompatibleIso (S : Scheme.{u}) :
    RingedSite.Hom.moduleGlobalSectionsFunctor.{u} (coefficientSite (𝟙 S)) ⋙
        ModuleCat.restrictScalars (coefficientCompatibleScalarMap S) ≅
      coefficientOrdinaryGlobalSections S :=
  Functor.isoWhiskerRight (DeRham.coefficientSectionsTopIso (𝟙 S))
      (ModuleCat.restrictScalars (coefficientCompatibleScalarMap S)) ≪≫
  Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft
    (SheafOfModules.evaluation.{u} (coefficientSite (𝟙 S)).structureSheaf (Opposite.op ⊤))
    (ModuleCat.restrictScalarsComp' (coefficientCompatibleScalarMap S)
      (DeRham.coefficientTopRingMap (𝟙 S)) (coefficientGlobalSectionsScalarMap S)
      (coefficientCompatibleScalarMap_top S).symm).symm

/-- Associated coefficient modules for the same scalar map as actual derived sections. -/
noncomputable abbrev coefficientGlobalAssociated (S : Scheme.{u}) :=
  RingedSpace.Module.Associated.functor (X := DeRham.coefficientRingedSpace (𝟙 S))
    (coefficientGlobalSectionsScalarMap S)

/-- The ordinary associated-module adjunction uses evaluation at the terminal open,
followed by restriction along the identity inverse-image unit. -/
noncomputable def coefficientOrdinaryGlobalAdjunction (S : Scheme.{u}) :
    coefficientGlobalAssociated S ⊣ coefficientOrdinaryGlobalSections S :=
  RingedSpace.Module.Associated.adjunction (X := DeRham.coefficientRingedSpace (𝟙 S))
    (coefficientGlobalSectionsScalarMap S)

instance coefficientGlobalAssociated_additive (S : Scheme.{u}) :
    (coefficientGlobalAssociated S).Additive :=
  @CategoryTheory.Adjunction.left_adjoint_additive _ _ _ _ _ _ _ _
    (coefficientOrdinaryGlobalAdjunction S) (coefficientOrdinaryGlobalSections_additive S)

instance coefficientGlobalAssociated_hasLeftDerived (S : Scheme.{u}) :
    (Functor.Homotopy.toDerived (coefficientGlobalAssociated S)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{u} (Scheme.globalSectionsRing S)) (up ℤ)) :=
  Functor.ModuleCatCellModel.hasLeftDerivedFunctor.{u, u} (coefficientGlobalAssociated S)

/-- Actual associated modules on the specified module-cell replacement. -/
noncomputable abbrev coefficientDerivedAssociated (S : Scheme.{u}) :=
  Functor.ModuleCatCellModel.derived.{u, u} (coefficientGlobalAssociated S)

/-- Exact restriction of scalars commutes with the right-derived terminal-open sections.
The maps come from the same K-injective replacement and exact-functor comparison. -/
noncomputable def coefficientGlobalSectionsDerivedIso (S : Scheme.{u}) :
    Functor.RightDerived.Homotopy.functor (coefficientOrdinaryGlobalSections S) ≅
      coefficientDerivedGlobalSections S :=
  (Functor.KInjectiveModel.Homotopy.isoOfModel
    (coefficientOrdinaryGlobalSections S) _
    (Functor.RightDerived.Homotopy.unit (coefficientOrdinaryGlobalSections S))).symm ≪≫
  (Functor.KInjectiveModel.postcomposeIso
    (SheafOfModules.evaluation.{u} (coefficientSite (𝟙 S)).structureSheaf (Opposite.op ⊤))
    (ModuleCat.restrictScalars (coefficientGlobalSectionsScalarMap S))).symm ≪≫
  Functor.isoWhiskerRight
    (Functor.KInjectiveModel.Homotopy.isoOfModel
      (SheafOfModules.evaluation.{u} (coefficientSite (𝟙 S)).structureSheaf (Opposite.op ⊤))
      (RingedSite.Hom.moduleSectionsDerived.{u} (coefficientSite (𝟙 S)) ⊤)
      (Functor.RightDerived.Homotopy.unit
        (SheafOfModules.evaluation.{u} (coefficientSite (𝟙 S)).structureSheaf (Opposite.op ⊤))))
    (ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S))

/-- The native compatible-sections presentation, restricted along the prescribed
scalar map, compared with actual coefficient sections. Every comparison comes
from the specified K-injective model and terminal-open evaluation. -/
noncomputable def coefficientNativeGlobalSectionsIso (S : Scheme.{u}) :
    Functor.RightDerived.Homotopy.functor
        (RingedSite.Hom.moduleGlobalSectionsFunctor.{u} (coefficientSite (𝟙 S))) ⋙
      ModuleCat.derivedRestrictionOfScalars (coefficientCompatibleScalarMap S) ≅
        coefficientDerivedGlobalSections S :=
  Functor.isoWhiskerRight
      (Functor.KInjectiveModel.Homotopy.isoOfModel _ _
        (Functor.RightDerived.Homotopy.unit
          (RingedSite.Hom.moduleGlobalSectionsFunctor.{u} (coefficientSite (𝟙 S))))).symm
      (ModuleCat.derivedRestrictionOfScalars (coefficientCompatibleScalarMap S)) ≪≫
    Functor.KInjectiveModel.postcomposeIso _
      (ModuleCat.restrictScalars (coefficientCompatibleScalarMap S)) ≪≫
    Functor.KInjectiveModel.mapIso _ (coefficientOrdinaryCompatibleIso S) ≪≫
    Functor.KInjectiveModel.Homotopy.isoOfModel _ _
      (Functor.RightDerived.Homotopy.unit (coefficientOrdinaryGlobalSections S)) ≪≫
    coefficientGlobalSectionsDerivedIso S

set_option backward.isDefEq.respectTransparency false in
/-- The actual derived associated-module/global-sections adjunction. The right adjoint
is the fixed `coefficientDerivedGlobalSections S`, with no model or comparison input. -/
noncomputable def coefficientGlobalDerivedAdjunction (S : Scheme.{u}) :
    coefficientDerivedAssociated S ⊣ coefficientDerivedGlobalSections S := by
  let A := coefficientGlobalAssociated S
  let F := coefficientOrdinaryGlobalSections S
  letI : A.Additive := coefficientGlobalAssociated_additive S
  letI : F.Additive := coefficientOrdinaryGlobalSections_additive S
  let LF := Functor.LeftDerived.Homotopy.functor A
  let RF := Functor.RightDerived.Homotopy.functor F
  let L1 := DerivedCategory.Qh.{u + 1} (C := ModuleCat.{u} (Scheme.globalSectionsRing S))
  let L2 := RingedSite.Hom.moduleLocalization.{u} (coefficientSite (𝟙 S))
  let W1 := HomotopyCategory.quasiIso (ModuleCat.{u} (Scheme.globalSectionsRing S)) (up ℤ)
  let W2 := HomotopyCategory.quasiIso (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) (up ℤ)
  let hL1 : L1.IsLocalization W1 := by
    dsimp only [L1, W1]
    infer_instance
  let hL2 : L2.IsLocalization W2 := by
    dsimp only [L2, W2, RingedSite.Hom.moduleLocalization]
    infer_instance
  let hLeft := Functor.ModuleCatCellModel.postcompose.{u, u} A RF
  let hRight := Functor.KInjectiveModel.Homotopy.postcompose F RF
    (Functor.RightDerived.Homotopy.unit F) LF
  let adj := @Adjunction.mapHomotopyCategoryAdjunction _ _ _ _ _ _ _ _
    (coefficientGlobalAssociated_additive S) (coefficientOrdinaryGlobalSections_additive S)
    (coefficientOrdinaryGlobalAdjunction S)
  let derivedAdj : LF ⊣ RF :=
    @CategoryTheory.Adjunction.derived _ _ _ _ _ _ _ _ _ _ adj
      L1 L2 W1 W2 hL1 hL2 LF RF
      (Functor.LeftDerived.Homotopy.counit A) (Functor.RightDerived.Homotopy.unit F)
      (by infer_instance) (by infer_instance) hLeft hRight
  exact Adjunction.ofNatIsoRight
    (derivedAdj.ofNatIsoLeft (Functor.ModuleCatCellModel.publicCellIso.{u, u} A))
    (coefficientGlobalSectionsDerivedIso S)

/-- The derived global sections of a finite-order differential-operator complex,
represented through derived direct image to the base coefficient site. -/
noncomputable abbrev derivedGlobalSections {X S : Scheme.{u}} (a : X ⟶ S)
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived (coefficientPushforwardHom a))
      (RingedSite.Hom.ModuleQis (coefficientSite a))]
    (globalSections : CoefficientGlobalSections S)
    (F : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat a) ℤ) :
    DerivedCategory (ModuleCat.{u} (Scheme.globalSectionsRing S)) :=
  globalSections.obj
    ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom a)).obj
      (coefficientObject a F))

/-- The derived global sections of the total external product of two
finite-order differential-operator complexes. -/
noncomputable abbrev totalDerivedGlobalSections {S X Y : Scheme.{u}}
    (a : X ⟶ S) (b : Y ⟶ S)
    [(RingedSite.Hom.modulePushforward.{u} (leftCoefficientHom a b)).IsRightAdjoint]
    [(RingedSite.Hom.modulePushforward.{u} (rightCoefficientHom a b)).IsRightAdjoint]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived (fiberCoefficientHom a b))
      (RingedSite.Hom.ModuleQis (coefficientSite (pullback.fst a b ≫ a)))]
    (T : Hom.FiniteOrderDifferentialOperatorCat a ⥤
      Hom.FiniteOrderDifferentialOperatorCat b ⥤
        Hom.FiniteOrderDifferentialOperatorCat (pullback.fst a b ≫ a))
    (hT : Hom.IsExternalTensorProductFunctor a b (Functor.uncurry.obj T))
    [T.PreservesZeroMorphisms] [∀ M, (T.obj M).PreservesZeroMorphisms]
    (globalSections : CoefficientGlobalSections S)
    (F : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat a) ℤ)
    (G : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat b) ℤ)
    [HomologicalComplex.HasMapBifunctor F G T (up ℤ)] :
    DerivedCategory (ModuleCat.{u} (Scheme.globalSectionsRing S)) :=
  globalSections.obj
    ((RingedSite.Hom.modulePushforwardDerived (fiberCoefficientHom a b)).obj
      (externalTotal a b T hT F G))

/-- A tensor-compatible adjunction model for a chosen realization of derived global sections.
The coefficient-side derived tensor remains explicit because localization models need not be
definitionally equal. -/
abbrev CoefficientGlobalTensorModel (S : Scheme.{u})
    (globalSections : CoefficientGlobalSections S)
    (coefficientDerivedTensor :
      CoefficientDerived (𝟙 S) ⥤ CoefficientDerived (𝟙 S) ⥤ CoefficientDerived (𝟙 S)) :=
  CategoryTheory.Adjunction.TensorModel globalSections
    (AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor.globalSectionsCurried S.toRingedSpace)
    coefficientDerivedTensor

/-- The standard derived tensor comparison for actual associated coefficient modules.
Its forward morphism is the localized cell composite in the ringed-site owner. -/
noncomputable def coefficientGlobalAssociatedTensorIso (S : Scheme.{u}) :
    RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace ⋙
        coefficientDerivedAssociated S ≅
      (coefficientDerivedAssociated S).prod (coefficientDerivedAssociated S) ⋙
        DerivedCategory.DerivedTensor.Bifunctor.functor
          (C := RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) :=
  RingedSite.Hom.ModuleSections.AssociatedTensor.comparisonIso
    (associatedAdditive := coefficientGlobalAssociated_additive S)
    (associatedMonoidal := RingedSpace.Module.Associated.functorMonoidal
      (X := DeRham.coefficientRingedSpace (𝟙 S)) (coefficientGlobalSectionsScalarMap S))
    (associatedColimits := (coefficientOrdinaryGlobalAdjunction S).leftAdjoint_preservesColimits)
    (associatedSmallColimits := (coefficientOrdinaryGlobalAdjunction S).leftAdjoint_preservesColimits)
    (RingedSpace.DeRham.coefficients
      (𝟙 S.toRingedSpace : S.toRingedSpace ⟶ S.toRingedSpace))
    (coefficientGlobalAssociated S)

set_option backward.isDefEq.respectTransparency false in
/-- The standard tensor model of fixed coefficient-derived global sections. No
comparison, alternative realization, or arbitrary tensor model is an input. -/
noncomputable def standardCoefficientGlobalTensorModel (S : Scheme.{u}) :
    CoefficientGlobalTensorModel S (coefficientDerivedGlobalSections S)
      (RelativeCupProduct.coefficientDerivedTensor (𝟙 S)) where
  left := coefficientDerivedAssociated S
  adjunction := coefficientGlobalDerivedAdjunction S
  comparison P Q := (coefficientGlobalAssociatedTensorIso S).app (P, Q)
  comparison_naturality_left f Q := by
    simpa using (coefficientGlobalAssociatedTensorIso S).hom.naturality (Prod.mkHom f (𝟙 Q))
  comparison_naturality_right P {_ _} g := by
    simpa using (coefficientGlobalAssociatedTensorIso S).hom.naturality (Prod.mkHom (𝟙 P) g)

/-- The tensor comparison on the fixed, actual RΓ. -/
noncomputable def coefficientGlobalTensorComparison (S : Scheme.{u})
    (K L : CoefficientDerived (𝟙 S)) :
    ((RingedSpace.ModuleDerived.Tensor.globalSectionsCurried S.toRingedSpace).obj
        ((coefficientDerivedGlobalSections S).obj K)).obj
        ((coefficientDerivedGlobalSections S).obj L) ⟶
      (coefficientDerivedGlobalSections S).obj
        (((RelativeCupProduct.coefficientDerivedTensor (𝟙 S)).obj K).obj L) :=
  (standardCoefficientGlobalTensorModel S).cupProduct K L

/-- Transposition recovers the specified tensor comparison followed by the two
counits of the actual coefficient-derived adjunction. -/
theorem coefficientGlobalTensorComparison_spec (S : Scheme.{u})
    (K L : CoefficientDerived (𝟙 S)) :
    ((coefficientGlobalDerivedAdjunction S).homEquiv _ _).symm
        (coefficientGlobalTensorComparison S K L) =
      (coefficientGlobalAssociatedTensorIso S).hom.app
          ((coefficientDerivedGlobalSections S).obj K,
            (coefficientDerivedGlobalSections S).obj L) ≫
        ((RelativeCupProduct.coefficientDerivedTensor (𝟙 S)).map
          ((coefficientGlobalDerivedAdjunction S).counit.app K)).app
            ((coefficientDerivedAssociated S).obj
              ((coefficientDerivedGlobalSections S).obj L)) ≫
        ((RelativeCupProduct.coefficientDerivedTensor (𝟙 S)).obj K).map
          ((coefficientGlobalDerivedAdjunction S).counit.app L) :=
  (standardCoefficientGlobalTensorModel S).cupProduct_spec K L

/-- The composite of a tensor comparison for derived global sections with derived global
sections of a supplied relative cup-product morphism. -/
noncomputable def globalCupProduct {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    [(RingedSite.Hom.modulePushforward.{u} (leftCoefficientHom a b)).IsRightAdjoint]
    [(RingedSite.Hom.modulePushforward.{u} (rightCoefficientHom a b)).IsRightAdjoint]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived (coefficientPushforwardHom a))
      (RingedSite.Hom.ModuleQis (coefficientSite a))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived (coefficientPushforwardHom b))
      (RingedSite.Hom.ModuleQis (coefficientSite b))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived (fiberCoefficientHom a b))
      (RingedSite.Hom.ModuleQis (coefficientSite (pullback.fst a b ≫ a)))]
    (T : Hom.FiniteOrderDifferentialOperatorCat a ⥤
      Hom.FiniteOrderDifferentialOperatorCat b ⥤
        Hom.FiniteOrderDifferentialOperatorCat (pullback.fst a b ≫ a))
    (hT : Hom.IsExternalTensorProductFunctor a b (Functor.uncurry.obj T))
    [T.PreservesZeroMorphisms] [∀ M, (T.obj M).PreservesZeroMorphisms]
    (F : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat a) ℤ)
    (G : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat b) ℤ)
    [HomologicalComplex.HasMapBifunctor F G T (up ℤ)]
    (globalSections : CoefficientGlobalSections S)
    (coefficientDerivedTensor :
      CoefficientDerived (𝟙 S) ⥤ CoefficientDerived (𝟙 S) ⥤ CoefficientDerived (𝟙 S))
    (model : CoefficientGlobalTensorModel S globalSections coefficientDerivedTensor)
    (relativeCupProduct :
      ((coefficientDerivedTensor.obj
          ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom a)).obj
            (coefficientObject a F))).obj
        ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom b)).obj
          (coefficientObject b G))) ⟶
        (RingedSite.Hom.modulePushforwardDerived (fiberCoefficientHom a b)).obj
          (externalTotal a b T hT F G)) :
    ((AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor.globalSectionsCurried
        S.toRingedSpace).obj (derivedGlobalSections a globalSections F)).obj
        (derivedGlobalSections b globalSections G) ⟶
      totalDerivedGlobalSections a b T hT globalSections F G :=
  model.cupProduct
      ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom a)).obj
        (coefficientObject a F))
      ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom b)).obj
        (coefficientObject b G)) ≫
    globalSections.map relativeCupProduct

/-- The generic global cup product is the tensor comparison followed by the image of the
supplied relative cup-product morphism. -/
theorem globalCupProduct_eq {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    [(RingedSite.Hom.modulePushforward.{u} (leftCoefficientHom a b)).IsRightAdjoint]
    [(RingedSite.Hom.modulePushforward.{u} (rightCoefficientHom a b)).IsRightAdjoint]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived (coefficientPushforwardHom a))
      (RingedSite.Hom.ModuleQis (coefficientSite a))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived (coefficientPushforwardHom b))
      (RingedSite.Hom.ModuleQis (coefficientSite b))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived (fiberCoefficientHom a b))
      (RingedSite.Hom.ModuleQis (coefficientSite (pullback.fst a b ≫ a)))]
    (T : Hom.FiniteOrderDifferentialOperatorCat a ⥤
      Hom.FiniteOrderDifferentialOperatorCat b ⥤
        Hom.FiniteOrderDifferentialOperatorCat (pullback.fst a b ≫ a))
    (hT : Hom.IsExternalTensorProductFunctor a b (Functor.uncurry.obj T))
    [T.PreservesZeroMorphisms] [∀ M, (T.obj M).PreservesZeroMorphisms]
    (F : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat a) ℤ)
    (G : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat b) ℤ)
    [HomologicalComplex.HasMapBifunctor F G T (up ℤ)]
    (globalSections : CoefficientGlobalSections S)
    (coefficientDerivedTensor :
      CoefficientDerived (𝟙 S) ⥤ CoefficientDerived (𝟙 S) ⥤ CoefficientDerived (𝟙 S))
    (model : CoefficientGlobalTensorModel S globalSections coefficientDerivedTensor)
    (relativeCupProduct :
      ((coefficientDerivedTensor.obj
          ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom a)).obj
            (coefficientObject a F))).obj
        ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom b)).obj
          (coefficientObject b G))) ⟶
        (RingedSite.Hom.modulePushforwardDerived (fiberCoefficientHom a b)).obj
          (externalTotal a b T hT F G)) :
    globalCupProduct a b T hT F G globalSections coefficientDerivedTensor model
        relativeCupProduct =
      model.cupProduct
          ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom a)).obj
            (coefficientObject a F))
          ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom b)).obj
            (coefficientObject b G)) ≫
        globalSections.map relativeCupProduct := rfl

section Canonical

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
variable
  [(RingedSite.Hom.modulePushforward.{u} (leftCoefficientHom a b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (rightCoefficientHom a b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (coefficientPushforwardHom a)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (coefficientPushforwardHom b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (fiberCoefficientHom a b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (rightFiberCoefficientHom a b)).IsRightAdjoint]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (leftCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite a))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (rightCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite b))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (coefficientPushforwardHom a))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (coefficientPushforwardHom b))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
  [fiberPullbackHasLeftDerived : Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (fiberCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
  [rightFiberPullbackHasLeftDerived : Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (rightFiberCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (leftCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (rightCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (coefficientPushforwardHom a))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite a))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (coefficientPushforwardHom b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite b))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (fiberCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (rightFiberCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (leftCoefficientHom a b)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (rightCoefficientHom a b)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (coefficientPushforwardHom a)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (coefficientPushforwardHom b)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (fiberCoefficientHom a b)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (rightFiberCoefficientHom a b)]
  [IsIso (@RingedSite.Hom.modulePullbackDerived.compComparison.{u}
    _ _ _ (leftCoefficientHom a b) (coefficientPushforwardHom a)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance
    fiberPullbackHasLeftDerived)]
  [IsIso (@RingedSite.Hom.modulePullbackDerived.compComparison.{u}
    _ _ _ (rightCoefficientHom a b) (coefficientPushforwardHom b)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance
    rightFiberPullbackHasLeftDerived)]
  [Functor.Monoidal
    (RingedSite.Hom.modulePullbackHomotopy.{u} (fiberCoefficientHom a b))]
  [HomotopyCategory.Koszul.TensorDescends
    (C := RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S)))]
  [HomotopyCategory.Koszul.TensorDescends
    (C := RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [@CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
    (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 S)))
    _ _ _ _ _ _ _]
  [@CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
    (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory
      (coefficientSite (pullback.fst a b ≫ a))) _ _ _ _ _ _ _]
  [RelativeCupProduct.PullbackTensorTargetIsLeftDerived a b]

/-- The canonical global cup product from the derived tensor of the two derived global-section
objects to the derived global sections of their total external product. -/
noncomputable def canonicalGlobalCupProduct
    (T : Hom.FiniteOrderDifferentialOperatorCat a ⥤
      Hom.FiniteOrderDifferentialOperatorCat b ⥤
        Hom.FiniteOrderDifferentialOperatorCat (pullback.fst a b ≫ a))
    (hT : Hom.IsExternalTensorProductFunctor a b (Functor.uncurry.obj T))
    [T.PreservesZeroMorphisms] [∀ M, (T.obj M).PreservesZeroMorphisms]
    (F : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat a) ℤ)
    (G : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat b) ℤ)
    [HomologicalComplex.HasMapBifunctor F G T (up ℤ)] :
    ((AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor.globalSectionsCurried
        S.toRingedSpace).obj
      (derivedGlobalSections a (coefficientDerivedGlobalSections S) F)).obj
        (derivedGlobalSections b (coefficientDerivedGlobalSections S) G) ⟶
      totalDerivedGlobalSections a b T hT (coefficientDerivedGlobalSections S) F G :=
  globalCupProduct a b T hT F G (coefficientDerivedGlobalSections S)
    (RelativeCupProduct.coefficientDerivedTensor (𝟙 S))
    (standardCoefficientGlobalTensorModel S)
    (RelativeCupProduct.map a b T hT F G)

/-- The canonical global cup product is the tensor comparison followed by derived global
sections of the canonical relative cup-product map. -/
theorem canonicalGlobalCupProduct_eq
    (T : Hom.FiniteOrderDifferentialOperatorCat a ⥤
      Hom.FiniteOrderDifferentialOperatorCat b ⥤
        Hom.FiniteOrderDifferentialOperatorCat (pullback.fst a b ≫ a))
    (hT : Hom.IsExternalTensorProductFunctor a b (Functor.uncurry.obj T))
    [T.PreservesZeroMorphisms] [∀ M, (T.obj M).PreservesZeroMorphisms]
    (F : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat a) ℤ)
    (G : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat b) ℤ)
    [HomologicalComplex.HasMapBifunctor F G T (up ℤ)] :
    canonicalGlobalCupProduct a b T hT F G =
      (standardCoefficientGlobalTensorModel S).cupProduct
          ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom a)).obj
            (coefficientObject a F))
          ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom b)).obj
            (coefficientObject b G)) ≫
        (coefficientDerivedGlobalSections S).map (RelativeCupProduct.map a b T hT F G) := rfl

end Canonical

end AlgebraicGeometry.Scheme.Modules.Kunneth

end
