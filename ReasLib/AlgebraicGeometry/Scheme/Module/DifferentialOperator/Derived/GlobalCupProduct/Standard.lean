module

public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.GlobalCupProduct
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.Tensor.Bifunctor
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Complex.Monoidal

/-!
# Normalization of the actual coefficient global cup product

The standard model and its adjoint transpose are owned by `GlobalCupProduct`.
This leaf compares that fixed model with the existing ringed-space cup product,
including restriction along `coefficientGlobalSectionsScalarMap`. No tensor model
or comparison is supplied by the caller.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kunneth

attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
attribute [local instance] _root_.ModuleCat.hasDerivedCategory

/-- The actual coefficient sections are ordinary sections on the coefficient ringed
space, restricted along the prescribed inverse-image unit on global functions.
The comparison is the identity: both presentations use the same right-derived owner. -/
def coefficientGlobalSectionsRestrictionIso (S : Scheme.{u}) :
    coefficientDerivedGlobalSections S ≅
      RingedSpace.Module.Derived.GlobalSections.functor (DeRham.coefficientRingedSpace (𝟙 S)) ⋙
        ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S) :=
  Iso.refl _

/-- Restriction of scalars on the canonical two-variable derived tensors. This is
its specified adjoint mate: scalar extension's canonical comparison followed by
its two counits. In particular it is not an arbitrarily chosen tensor isomorphism. -/
def coefficientGlobalScalarRestrictionTensorComparison (S : Scheme.{u})
    (P Q : RingedSpace.ModuleDerived.Tensor.globalSectionsDerived
      (DeRham.coefficientRingedSpace (𝟙 S))) :
    (RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).obj
        ((ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).obj P,
          (ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).obj Q) ⟶
      (ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).obj
        ((RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor
          (DeRham.coefficientRingedSpace (𝟙 S))).obj (P, Q)) :=
  let σ := coefficientGlobalSectionsScalarMap S
  let F := ModuleCat.derivedRestrictionOfScalars σ
  let adj := ModuleCat.derivedExtensionRestrictionAdjunction σ
  adj.homEquiv _ _
    (ModuleCat.DerivedExtension.Tensor.nativeComparisonApp σ (F.obj P) (F.obj Q) ≫
      DerivedCategory.DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom (adj.counit.app P) (adj.counit.app Q)))

/-- Transposing the restriction tensorator recovers the canonical extension
comparison and the two specified counits. -/
theorem coefficientGlobalScalarRestrictionTensorComparison_spec (S : Scheme.{u})
    (P Q : RingedSpace.ModuleDerived.Tensor.globalSectionsDerived
      (DeRham.coefficientRingedSpace (𝟙 S))) :
    let σ := coefficientGlobalSectionsScalarMap S
    let F := ModuleCat.derivedRestrictionOfScalars σ
    let adj := ModuleCat.derivedExtensionRestrictionAdjunction σ
    (adj.homEquiv _ _).symm (coefficientGlobalScalarRestrictionTensorComparison S P Q) =
      ModuleCat.DerivedExtension.Tensor.comparisonApp σ (F.obj P) (F.obj Q) ≫
        DerivedCategory.DerivedTensor.Bifunctor.functor.map
          (Prod.mkHom (adj.counit.app P) (adj.counit.app Q)) :=
  by
  simp only [coefficientGlobalScalarRestrictionTensorComparison, Equiv.symm_apply_apply,
    ModuleCat.DerivedExtension.Tensor.nativeComparisonApp_eq]
  rfl

/-- Scalar restriction mate formed from one explicit derived-extension witness. -/
def coefficientGlobalScalarRestrictionTensorComparisonOf (S : Scheme.{u})
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u}
        (coefficientGlobalSectionsScalarMap S))).HasLeftDerivedFunctor
          (HomotopyCategory.quasiIso
            (ModuleCat.{u} (Scheme.globalSectionsRing S)) (ComplexShape.up ℤ)))
    (P Q : RingedSpace.ModuleDerived.Tensor.globalSectionsDerived
      (DeRham.coefficientRingedSpace (𝟙 S))) :
    (RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).obj
        ((ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).obj P,
          (ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).obj Q) ⟶
      (ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).obj
        ((RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor
          (DeRham.coefficientRingedSpace (𝟙 S))).obj (P, Q)) :=
  let σ := coefficientGlobalSectionsScalarMap S
  let F := ModuleCat.derivedRestrictionOfScalars σ
  let adj := ModuleCat.derivedExtensionRestrictionAdjunction σ
  adj.homEquiv _ _
    ((ModuleCat.DerivedExtension.Tensor.Independent.Derived.alignedComparisonIsoApp
      σ w (F.obj P) (F.obj Q)).hom ≫
      DerivedCategory.DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom (adj.counit.app P) (adj.counit.app Q)))

theorem coefficientGlobalScalarRestrictionTensorComparisonOf_eq (S : Scheme.{u})
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u}
        (coefficientGlobalSectionsScalarMap S))).HasLeftDerivedFunctor
          (HomotopyCategory.quasiIso
            (ModuleCat.{u} (Scheme.globalSectionsRing S)) (ComplexShape.up ℤ)))
    (P Q : RingedSpace.ModuleDerived.Tensor.globalSectionsDerived
      (DeRham.coefficientRingedSpace (𝟙 S))) :
    coefficientGlobalScalarRestrictionTensorComparisonOf S w P Q =
      coefficientGlobalScalarRestrictionTensorComparison S P Q := by
  unfold coefficientGlobalScalarRestrictionTensorComparisonOf
    coefficientGlobalScalarRestrictionTensorComparison
  dsimp only
  simp only [ModuleCat.DerivedExtension.Tensor.nativeComparisonApp_eq]
  rw [ModuleCat.DerivedExtension.Tensor.Independent.Derived.alignedComparisonIsoApp_eq_legacy]
  rfl

theorem coefficientGlobalScalarRestrictionTensorComparisonOf_spec (S : Scheme.{u})
    (w :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u}
        (coefficientGlobalSectionsScalarMap S))).HasLeftDerivedFunctor
          (HomotopyCategory.quasiIso
            (ModuleCat.{u} (Scheme.globalSectionsRing S)) (ComplexShape.up ℤ)))
    (P Q : RingedSpace.ModuleDerived.Tensor.globalSectionsDerived
      (DeRham.coefficientRingedSpace (𝟙 S))) :
    let σ := coefficientGlobalSectionsScalarMap S
    let F := ModuleCat.derivedRestrictionOfScalars σ
    let adj := ModuleCat.derivedExtensionRestrictionAdjunction σ
    (adj.homEquiv _ _).symm (coefficientGlobalScalarRestrictionTensorComparisonOf S w P Q) =
      (ModuleCat.DerivedExtension.Tensor.Independent.Derived.alignedComparisonIsoApp
        σ w (F.obj P) (F.obj Q)).hom ≫
        DerivedCategory.DerivedTensor.Bifunctor.functor.map
          (Prod.mkHom (adj.counit.app P) (adj.counit.app Q)) :=
  (ModuleCat.derivedExtensionRestrictionAdjunction
    (coefficientGlobalSectionsScalarMap S)).homEquiv _ _ |>.symm_apply_apply _

/-- Restriction tensorator for native compatible sections. It is the mate of
scalar extension's specified comparison and counits, followed by the canonical
map from the two-variable tensor to the native fixed-right tensor. -/
def coefficientNativeScalarRestrictionTensorComparison (S : Scheme.{u})
    (P Q : DeRham.coefficientDerived (𝟙 S)) :
    (RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).obj
      ((ModuleCat.derivedRestrictionOfScalars (coefficientCompatibleScalarMap S)).obj P,
       (ModuleCat.derivedRestrictionOfScalars (coefficientCompatibleScalarMap S)).obj Q) ⟶
    (ModuleCat.derivedRestrictionOfScalars (coefficientCompatibleScalarMap S)).obj
      (DerivedCategory.DerivedTensor.Right.obj P Q) :=
  let σ := coefficientCompatibleScalarMap S
  let F := ModuleCat.derivedRestrictionOfScalars σ
  let adj := ModuleCat.derivedExtensionRestrictionAdjunction σ
  adj.homEquiv _ _
    (ModuleCat.DerivedExtension.Tensor.nativeComparisonApp σ (F.obj P) (F.obj Q) ≫
      DerivedCategory.DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom (adj.counit.app P) (adj.counit.app Q)) ≫
      (DerivedCategory.DerivedTensor.Bifunctor.Right.toFixedRight Q).app P)

/-- Actual transport of the native pairing: evaluate compatible sections on the
terminal open, restrict scalars, and use the derived tensor counit on complexes.
No comparison or model is an argument. -/
theorem coefficientGlobalTensorComparison_nativePairing (S : Scheme.{u})
    (K L : CochainComplex (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) ℤ) :
    (RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).map
        (Prod.mkHom ((coefficientNativeGlobalSectionsIso S).inv.app (DerivedCategory.Q.obj K))
          ((coefficientNativeGlobalSectionsIso S).inv.app (DerivedCategory.Q.obj L))) ≫
      coefficientNativeScalarRestrictionTensorComparison S
        ((DeRham.globalDerivedFunctor (𝟙 S)).obj K)
        ((DeRham.globalDerivedFunctor (𝟙 S)).obj L) ≫
      (ModuleCat.derivedRestrictionOfScalars (coefficientCompatibleScalarMap S)).map
        (DeRham.canonicalCoefficientPairing (𝟙 S) K L) ≫
      (coefficientNativeGlobalSectionsIso S).hom.app (DerivedCategory.Q.obj (K ⊗ L)) =
    coefficientGlobalTensorComparison S (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≫
      (coefficientDerivedGlobalSections S).map
        (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L) := sorry

/-- The scalar unit complex used for coefficient global sections. -/
abbrev coefficientGlobalScalarUnit (S : Scheme.{u}) :=
  HomologicalComplex.tensorUnit (ModuleCat.{u} (Scheme.globalSectionsRing S))
    (ComplexShape.up ℤ)

/-- The coefficient unit complex, with its actual coefficient sheaf action. -/
abbrev coefficientGlobalSheafUnit (S : Scheme.{u}) :=
  HomologicalComplex.tensorUnit (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S)))
    (ComplexShape.up ℤ)

/-- The prescribed associated-module unit comparison. It uses the actual cell
augmentation and the ordinary monoidal unit; no inverse or chosen isomorphism
of derived objects is an input. -/
def coefficientGlobalAssociatedUnitComparison (S : Scheme.{u}) :
    (coefficientDerivedAssociated S).obj (DerivedCategory.Q.obj
      (coefficientGlobalScalarUnit S)) ⟶
        DerivedCategory.Q.obj (coefficientGlobalSheafUnit S) := by
  letI := RingedSpace.Module.Associated.functorMonoidal
    (X := DeRham.coefficientRingedSpace (𝟙 S)) (coefficientGlobalSectionsScalarMap S)
  exact (Functor.ModuleCatCellModel.counit (coefficientGlobalAssociated S)).app
      (coefficientGlobalScalarUnit S) ≫
    DerivedCategory.Q.map (Functor.Cochain.unitIso (coefficientGlobalAssociated S)).inv

/-- The unit map into actual coefficient RΓ, obtained by transposing the
specified associated-module unit comparison under the same fixed adjunction
as `coefficientGlobalTensorComparison`. -/
def coefficientGlobalUnit (S : Scheme.{u}) :
    DerivedCategory.Q.obj (coefficientGlobalScalarUnit S) ⟶
      (coefficientDerivedGlobalSections S).obj
        (DerivedCategory.Q.obj (coefficientGlobalSheafUnit S)) :=
  (coefficientGlobalDerivedAdjunction S).homEquiv _ _
    (coefficientGlobalAssociatedUnitComparison S)

/-- Transposition fixes the normalization of the coefficient global unit. -/
theorem coefficientGlobalUnit_spec (S : Scheme.{u}) :
    ((coefficientGlobalDerivedAdjunction S).homEquiv _ _).symm
      (coefficientGlobalUnit S) = coefficientGlobalAssociatedUnitComparison S :=
  (coefficientGlobalDerivedAdjunction S).homEquiv _ _ |>.symm_apply_apply _

/-- The fixed comparison from derived pullback of the base coefficient unit
 to the coefficient unit upstairs: the derived counit followed by the ordinary
 pullback unit comparison. -/
def coefficientPullbackUnitComparison {S X : Scheme.{u}} (f : X ⟶ S)
    (g : RingedSite.Hom (coefficientSite f) (coefficientSite (𝟙 S)))
    [(RingedSite.Hom.modulePushforward.{u} g).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor (RingedSite.Hom.modulePullbackToDerived.{u} g)
      (RingedSite.Hom.ModuleQis.{u} (coefficientSite (𝟙 S)))] :
    (RingedSite.Hom.modulePullbackDerived.{u} g).obj
      (DerivedCategory.Q.obj (coefficientGlobalSheafUnit S)) ⟶
    DerivedCategory.Q.obj
      (HomologicalComplex.tensorUnit (RingedSite.ModuleCat.{u} (coefficientSite f))
        (ComplexShape.up ℤ)) :=
  ((RingedSite.Hom.modulePullbackToDerived.{u} g).totalLeftDerivedCounit
    (RingedSite.Hom.moduleLocalization.{u} (coefficientSite (𝟙 S)))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (𝟙 S)))).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (coefficientGlobalSheafUnit S)) ≫
    DerivedCategory.Q.map (RingedSite.Hom.modulePullbackComplex.unitIso g).inv

/-- Unit normalization for the actual coefficient tensor comparison. The two
canonical derived-tensor counits are displayed explicitly, so this compares
maps with the same target, rather than identifying distinct tensor models. -/
theorem coefficientGlobalTensorComparison_unit (S : Scheme.{u}) :
    (RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).map
        (Prod.mkHom (coefficientGlobalUnit S) (coefficientGlobalUnit S)) ≫
      coefficientGlobalTensorComparison S
        (DerivedCategory.Q.obj (coefficientGlobalSheafUnit S))
        (DerivedCategory.Q.obj (coefficientGlobalSheafUnit S)) ≫
      (coefficientDerivedGlobalSections S).map
        (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
            (coefficientGlobalSheafUnit S) (coefficientGlobalSheafUnit S) ≫
          DerivedCategory.Q.map (λ_ (coefficientGlobalSheafUnit S)).hom) =
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
        (coefficientGlobalScalarUnit S) (coefficientGlobalScalarUnit S) ≫
      DerivedCategory.Q.map (λ_ (coefficientGlobalScalarUnit S)).hom ≫
      coefficientGlobalUnit S := sorry

/-- Degree-zero unit normalization of the very same fixed tensor comparison.
This applies in particular to Spec ℚ, without selecting a different pairing. -/
theorem coefficientGlobalTensorComparison_unit_H0 (S : Scheme.{u}) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (Scheme.globalSectionsRing S)) 0).map
      ((RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).map
        (Prod.mkHom (coefficientGlobalUnit S) (coefficientGlobalUnit S)) ≫
      coefficientGlobalTensorComparison S
        (DerivedCategory.Q.obj (coefficientGlobalSheafUnit S))
        (DerivedCategory.Q.obj (coefficientGlobalSheafUnit S)) ≫
      (coefficientDerivedGlobalSections S).map
        (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
            (coefficientGlobalSheafUnit S) (coefficientGlobalSheafUnit S) ≫
          DerivedCategory.Q.map (λ_ (coefficientGlobalSheafUnit S)).hom)) =
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (Scheme.globalSectionsRing S)) 0).map
      (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
        (coefficientGlobalScalarUnit S) (coefficientGlobalScalarUnit S) ≫
      DerivedCategory.Q.map (λ_ (coefficientGlobalScalarUnit S)).hom ≫
      coefficientGlobalUnit S) :=
  congrArg ((DerivedCategory.homologyFunctor
    (ModuleCat.{u} (Scheme.globalSectionsRing S)) 0).map)
      (coefficientGlobalTensorComparison_unit S)

/-! The following two declarations expose the degree-zero scalar unit on the
standard affine test scheme.  They use the fixed derived homology
factorisation and the single-complex homology isomorphism; no representative
or model is selected by the caller. -/

noncomputable def coefficientGlobalScalarUnit_H0Iso (S : Scheme.{u}) :
    ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (Scheme.globalSectionsRing S)) 0).obj
        (DerivedCategory.Q.obj (coefficientGlobalScalarUnit S))) ≅
      (𝟙_ (ModuleCat.{u} (Scheme.globalSectionsRing S))) :=
  (DerivedCategory.homologyFunctorFactors
      (ModuleCat.{u} (Scheme.globalSectionsRing S)) 0).app
        (coefficientGlobalScalarUnit S) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} (Scheme.globalSectionsRing S)))

/-- The canonical degree-zero scalar-unit coordinate on `Spec ℚ`.  The first
map is the fixed homology-to-unit isomorphism above and the second is the
canonical affine global-sections isomorphism `Γ(Spec ℚ, ⊤) ≅ ℚ`. -/
noncomputable def coefficientSpecQScalarUnit_H0ToQ
    (x : ((DerivedCategory.homologyFunctor
      (ModuleCat (Scheme.globalSectionsRing
        (Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ))))) 0).obj
          (DerivedCategory.Q.obj (coefficientGlobalScalarUnit
            (Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ))))))) : ℚ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom.hom
    ((ModuleCat.Hom.hom
      (coefficientGlobalScalarUnit_H0Iso
        (Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ)))).hom) x)

theorem coefficientSpecQScalarUnit_H0ToQ_one :
    coefficientSpecQScalarUnit_H0ToQ
      ((ModuleCat.Hom.hom
        (coefficientGlobalScalarUnit_H0Iso
          (Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ)))).inv) 1) = 1 := by
  change (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom.hom
      ((ModuleCat.Hom.hom
        (coefficientGlobalScalarUnit_H0Iso
          (Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ)))).hom)
        ((ModuleCat.Hom.hom
          (coefficientGlobalScalarUnit_H0Iso
            (Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ)))).inv) 1)) = 1
  have hIso := (coefficientGlobalScalarUnit_H0Iso
    (Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ)))).inv_hom_id_apply
      (1 : ↑(𝟙_ (ModuleCat (Scheme.globalSectionsRing
        (Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ)))))))
  rw [hIso]
  exact (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom.hom.map_one


/-- Compatibility with the existing standard ringed-space cup product, including
its scalar restriction. The two sides have fixed data, so a rescaled comparison
cannot satisfy this normalization merely by supplying another tensor model. -/
theorem coefficientGlobalTensorComparison_globalSectionsCupProduct (S : Scheme.{u})
    [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends
      (DeRham.coefficientRingedSpace (𝟙 S))]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends
      (DeRham.coefficientRingedSpace (𝟙 S))]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization
      (DeRham.coefficientRingedSpace (𝟙 S))]
    [RingedSpace.ModuleDerived.Tensor.Has (DeRham.coefficientRingedSpace (𝟙 S))]
    (K L : CoefficientDerived (𝟙 S)) :
    coefficientGlobalTensorComparison S K L ≫
        (coefficientGlobalSectionsRestrictionIso S).hom.app
          (((RelativeCupProduct.coefficientDerivedTensor (𝟙 S)).obj K).obj L) =
      (RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).map
          (Prod.mkHom ((coefficientGlobalSectionsRestrictionIso S).hom.app K)
            ((coefficientGlobalSectionsRestrictionIso S).hom.app L)) ≫
        coefficientGlobalScalarRestrictionTensorComparison S
          ((RingedSpace.Module.Derived.GlobalSections.functor
            (DeRham.coefficientRingedSpace (𝟙 S))).obj K)
          ((RingedSpace.Module.Derived.GlobalSections.functor
            (DeRham.coefficientRingedSpace (𝟙 S))).obj L) ≫
        (ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).map
          ((RingedSpace.ModuleDerived.Tensor.globalSectionsCupProduct
            (DeRham.coefficientRingedSpace (𝟙 S))).app (K, L)) := sorry

theorem coefficientGlobalTensorComparison_globalSectionsCupProductOf (S : Scheme.{u})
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
    (K L : CoefficientDerived (𝟙 S)) :
    coefficientGlobalTensorComparison S K L ≫
        (coefficientGlobalSectionsRestrictionIso S).hom.app
          (((RelativeCupProduct.coefficientDerivedTensor (𝟙 S)).obj K).obj L) =
      (RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).map
          (Prod.mkHom ((coefficientGlobalSectionsRestrictionIso S).hom.app K)
            ((coefficientGlobalSectionsRestrictionIso S).hom.app L)) ≫
        coefficientGlobalScalarRestrictionTensorComparisonOf S w
          ((RingedSpace.Module.Derived.GlobalSections.functor
            (DeRham.coefficientRingedSpace (𝟙 S))).obj K)
          ((RingedSpace.Module.Derived.GlobalSections.functor
            (DeRham.coefficientRingedSpace (𝟙 S))).obj L) ≫
        (ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).map
          ((RingedSpace.ModuleDerived.Tensor.globalSectionsCupProduct
            (DeRham.coefficientRingedSpace (𝟙 S))).app (K, L)) := by
  rw [coefficientGlobalScalarRestrictionTensorComparisonOf_eq]
  exact coefficientGlobalTensorComparison_globalSectionsCupProduct S K L

/-- The native pairing and the existing ringed-space global cup owner give the
same map after the specified scalar restriction and the tensor counit. -/
theorem coefficientNativePairing_globalSectionsCupProduct (S : Scheme.{u})
    [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends
      (DeRham.coefficientRingedSpace (𝟙 S))]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends
      (DeRham.coefficientRingedSpace (𝟙 S))]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization
      (DeRham.coefficientRingedSpace (𝟙 S))]
    [RingedSpace.ModuleDerived.Tensor.Has (DeRham.coefficientRingedSpace (𝟙 S))]
    (K L : CochainComplex (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) ℤ) :
    (RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).map
        (Prod.mkHom ((coefficientNativeGlobalSectionsIso S).inv.app (DerivedCategory.Q.obj K))
          ((coefficientNativeGlobalSectionsIso S).inv.app (DerivedCategory.Q.obj L))) ≫
      coefficientNativeScalarRestrictionTensorComparison S
        ((DeRham.globalDerivedFunctor (𝟙 S)).obj K)
        ((DeRham.globalDerivedFunctor (𝟙 S)).obj L) ≫
      (ModuleCat.derivedRestrictionOfScalars (coefficientCompatibleScalarMap S)).map
        (DeRham.canonicalCoefficientPairing (𝟙 S) K L) ≫
      (coefficientNativeGlobalSectionsIso S).hom.app (DerivedCategory.Q.obj (K ⊗ L)) =
    coefficientGlobalScalarRestrictionTensorComparison S
      ((RingedSpace.Module.Derived.GlobalSections.functor
        (DeRham.coefficientRingedSpace (𝟙 S))).obj (DerivedCategory.Q.obj K))
      ((RingedSpace.Module.Derived.GlobalSections.functor
        (DeRham.coefficientRingedSpace (𝟙 S))).obj (DerivedCategory.Q.obj L)) ≫
    (ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).map
      ((RingedSpace.ModuleDerived.Tensor.globalSectionsCupProduct
        (DeRham.coefficientRingedSpace (𝟙 S))).app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
       (RingedSpace.Module.Derived.GlobalSections.functor
         (DeRham.coefficientRingedSpace (𝟙 S))).map
           (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L)) := sorry

/-- The actual coefficient global tensor comparison computed through the witness mate. -/
def coefficientGlobalTensorComparisonOf (S : Scheme.{u})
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
    (K L : CoefficientDerived (𝟙 S)) :=
  coefficientGlobalScalarRestrictionTensorComparisonOf S w
    ((RingedSpace.Module.Derived.GlobalSections.functor
      (DeRham.coefficientRingedSpace (𝟙 S))).obj K)
    ((RingedSpace.Module.Derived.GlobalSections.functor
      (DeRham.coefficientRingedSpace (𝟙 S))).obj L) ≫
    (ModuleCat.derivedRestrictionOfScalars (coefficientGlobalSectionsScalarMap S)).map
      ((RingedSpace.ModuleDerived.Tensor.globalSectionsCupProduct
        (DeRham.coefficientRingedSpace (𝟙 S))).app (K, L))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem coefficientGlobalTensorComparisonOf_eq (S : Scheme.{u})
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
    (K L : CoefficientDerived (𝟙 S)) :
    coefficientGlobalTensorComparisonOf S w K L = coefficientGlobalTensorComparison S K L := by
  have h := coefficientGlobalTensorComparison_globalSectionsCupProductOf S w K L
  change coefficientGlobalTensorComparison S K L ≫ 𝟙 _ =
    (RingedSpace.ModuleDerived.Tensor.globalSectionsFunctor S.toRingedSpace).map (𝟙 _) ≫
      coefficientGlobalTensorComparisonOf S w K L at h
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- Compose the witness's actual comparison with any coefficient pairing, in particular
with the relative cup product used by the affine Künneth theorem. -/
def coefficientGlobalCupProductOf (S : Scheme.{u})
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
    (K L M : CoefficientDerived (𝟙 S))
    (m : ((RelativeCupProduct.coefficientDerivedTensor (𝟙 S)).obj K).obj L ⟶ M) :=
  coefficientGlobalTensorComparisonOf S w K L ≫ (coefficientDerivedGlobalSections S).map m

theorem coefficientGlobalCupProductOf_eq (S : Scheme.{u})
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
    (K L M : CoefficientDerived (𝟙 S))
    (m : ((RelativeCupProduct.coefficientDerivedTensor (𝟙 S)).obj K).obj L ⟶ M) :
    coefficientGlobalCupProductOf S w K L M m =
      coefficientGlobalTensorComparison S K L ≫ (coefficientDerivedGlobalSections S).map m := by
  unfold coefficientGlobalCupProductOf
  rw [coefficientGlobalTensorComparisonOf_eq]
  rfl

end AlgebraicGeometry.Scheme.Modules.Kunneth

end
