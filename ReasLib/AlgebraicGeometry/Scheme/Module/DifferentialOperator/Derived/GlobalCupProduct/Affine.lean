module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.GlobalCupProduct.Standard

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kunneth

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
  [∀ K L : GradedObject ℤ
    (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))), GradedObject.HasTensor K L]
  [∀ K L M : GradedObject ℤ
    (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))),
    GradedObject.HasGoodTensor₁₂Tensor K L M]
  [∀ K L M : GradedObject ℤ
    (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))),
    GradedObject.HasGoodTensorTensor₂₃ K L M]
  [∀ K L M N : GradedObject ℤ
    (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))),
    GradedObject.HasTensor₄ObjExt K L M N]
  [∀ K L : GradedObject ℤ
    (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a))),
    GradedObject.HasTensor K L]
  [∀ K L M : GradedObject ℤ
    (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a))),
    GradedObject.HasGoodTensor₁₂Tensor K L M]
  [∀ K L M : GradedObject ℤ
    (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a))),
    GradedObject.HasGoodTensorTensor₂₃ K L M]
  [∀ K L M N : GradedObject ℤ
    (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a))),
    GradedObject.HasTensor₄ObjExt K L M N]
  [baseTensorDescends : @HomotopyCategory.Koszul.TensorDescends
    (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) _ _ _ _ _ _ _ _ _]
  [fiberTensorDescends : @HomotopyCategory.Koszul.TensorDescends
    (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a)))
    _ _ _ _ _ _ _ _ _]
  [pullbackMonoidal : @Functor.Monoidal _ _
    (@HomotopyCategory.Koszul.monoidalCategory
      (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S)))
      _ _ _ _ _ _ _ _ _ _ _) _ _
    (@HomotopyCategory.Koszul.monoidalCategory
      (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a)))
      _ _ _ _ _ _ _ _ _ _ _)
    (RingedSite.Hom.modulePullbackHomotopy.{u} (fiberCoefficientHom a b))]
  [baseBifunctorHas : @CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
    (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 S)))
    _ _ _ _ _ _ _]
  [fiberBifunctorHas : @CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
    (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory
      (coefficientSite (pullback.fst a b ≫ a))) _ _ _ _ _ _ _]
  [baseLocalization :
    (RingedSite.Hom.moduleLocalization.{u} (coefficientSite (𝟙 S))).IsLocalization
      (RingedSite.Hom.ModuleQis.{u} (coefficientSite (𝟙 S)))]
  [baseTensorLocalization :
    ((RingedSite.Hom.moduleLocalization.{u} (coefficientSite (𝟙 S))).prod
      (RingedSite.Hom.moduleLocalization.{u} (coefficientSite (𝟙 S)))).IsLocalization
        (@CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.qis
          (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) _ _)]
  [pullbackTensorTargetIsLeftDerived :
    RelativeCupProduct.PullbackTensorTargetIsLeftDerived a b]

/-- Over an affine base, the canonical global cup product of a bounded complex and a
bounded-below complex of relatively flat terms is an isomorphism when both source schemes
are compact with affine diagonal. The morphism is written using the fixed actual derived
sections and standard tensor model, followed by the canonical relative cup product. -/
theorem canonicalGlobalCupProductIsIso
    [IsAffine S] [CompactSpace X] [CompactSpace Y]
    [IsAffineHom (prod.lift (𝟙 X) (𝟙 X))]
    [IsAffineHom (prod.lift (𝟙 Y) (𝟙 Y))]
    (T : Hom.FiniteOrderDifferentialOperatorCat a ⥤
      Hom.FiniteOrderDifferentialOperatorCat b ⥤
        Hom.FiniteOrderDifferentialOperatorCat (pullback.fst a b ≫ a))
    (hT : Hom.IsExternalTensorProductFunctor a b (Functor.uncurry.obj T))
    [T.PreservesZeroMorphisms] [∀ M, (T.obj M).PreservesZeroMorphisms]
    (F : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat a) ℤ)
    (G : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat b) ℤ)
    [HomologicalComplex.HasMapBifunctor F G T (up ℤ)]
    [Fact (CochainComplex.bounded _ F)] [Fact (CochainComplex.plus _ G)]
    [∀ n, SheafOfModules.IsFlatOver
      (Hom.FiniteOrderDifferentialOperatorCat.underlying a (F.X n)) a.toShHom]
    [∀ n, SheafOfModules.IsFlatOver
      (Hom.FiniteOrderDifferentialOperatorCat.underlying b (G.X n)) b.toShHom] :
    IsIso (globalCupProduct a b T hT F G
      (coefficientDerivedGlobalSections S)
      (RelativeCupProduct.coefficientDerivedTensor (𝟙 S))
      (standardCoefficientGlobalTensorModel S)
      (@RelativeCupProduct.map S X Y a b
      _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _
      _ _ pullbackMonoidal baseTensorDescends fiberTensorDescends
      baseBifunctorHas fiberBifunctorHas pullbackTensorTargetIsLeftDerived
      T hT _ _ F G _)) := sorry

/-- The affine isomorphism theorem for the product formed with the displayed witness. -/
theorem canonicalGlobalCupProductIsIsoOf
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u}
        (coefficientGlobalSectionsScalarMap S))).HasLeftDerivedFunctor
          (HomotopyCategory.quasiIso
            (ModuleCat.{u} (Scheme.globalSectionsRing S)) (ComplexShape.up ℤ)))
    [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends
      (DeRham.coefficientRingedSpace (𝟙 S))]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends
      (DeRham.coefficientRingedSpace (𝟙 S))]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization
      (DeRham.coefficientRingedSpace (𝟙 S))]
    [RingedSpace.ModuleDerived.Tensor.Has (DeRham.coefficientRingedSpace (𝟙 S))]
    [IsAffine S] [CompactSpace X] [CompactSpace Y]
    [IsAffineHom (prod.lift (𝟙 X) (𝟙 X))]
    [IsAffineHom (prod.lift (𝟙 Y) (𝟙 Y))]
    (T : Hom.FiniteOrderDifferentialOperatorCat a ⥤
      Hom.FiniteOrderDifferentialOperatorCat b ⥤
        Hom.FiniteOrderDifferentialOperatorCat (pullback.fst a b ≫ a))
    (hT : Hom.IsExternalTensorProductFunctor a b (Functor.uncurry.obj T))
    [T.PreservesZeroMorphisms] [∀ M, (T.obj M).PreservesZeroMorphisms]
    (F : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat a) ℤ)
    (G : CochainComplex (Hom.FiniteOrderDifferentialOperatorCat b) ℤ)
    [HomologicalComplex.HasMapBifunctor F G T (up ℤ)]
    [Fact (CochainComplex.bounded _ F)] [Fact (CochainComplex.plus _ G)]
    [∀ n, SheafOfModules.IsFlatOver
      (Hom.FiniteOrderDifferentialOperatorCat.underlying a (F.X n)) a.toShHom]
    [∀ n, SheafOfModules.IsFlatOver
      (Hom.FiniteOrderDifferentialOperatorCat.underlying b (G.X n)) b.toShHom] :
    IsIso (coefficientGlobalCupProductOf S w
      ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom a)).obj
        (coefficientObject a F))
      ((RingedSite.Hom.modulePushforwardDerived (coefficientPushforwardHom b)).obj
        (coefficientObject b G))
      ((RingedSite.Hom.modulePushforwardDerived (fiberCoefficientHom a b)).obj
        (externalTotal a b T hT F G))
      (@RelativeCupProduct.map S X Y a b
      _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _
      _ _ pullbackMonoidal baseTensorDescends fiberTensorDescends
      baseBifunctorHas fiberBifunctorHas pullbackTensorTargetIsLeftDerived
      T hT _ _ F G _)) := by
  rw [coefficientGlobalCupProductOf_eq]
  exact canonicalGlobalCupProductIsIso a b T hT F G

end AlgebraicGeometry.Scheme.Modules.Kunneth

end
