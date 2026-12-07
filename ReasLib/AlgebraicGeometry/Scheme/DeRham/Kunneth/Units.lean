module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Derived
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction

/-!
# Units in the actual global de Rham Künneth factors and target

All transposes use `moduleDerivedAdjunction`, as does the canonical global
comparison. The target unit is transported from `CanonicalAction.unitMap`;
it is not a unit in the operator realization on the fiber product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Kunneth

attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

/-- Constant one in the actual coefficient realization of the operator complex.
The current baseline supplies the explicit operator/de Rham isomorphism, so
this local map uses its specified inverse on complexes. -/
def operatorUnitMap {S X : Scheme.{u}} (f : X ⟶ S) :
    HomologicalComplex.tensorUnit
      (RingedSite.ModuleCat.{u} (Modules.Kunneth.coefficientSite f)) (ComplexShape.up ℤ) ⟶
    (Hom.FiniteOrderDifferentialOperatorCat.toCoefficientComplex f).obj
      (extendedOperatorComplex f) :=
  SheafOfModules.RingedSite.DifferentialGradedAlgebra.oneHom (deRhamDGA f) ≫
    (operatorDeRhamIso f).inv

section Transport

variable {S X : Scheme.{u}} (f : X ⟶ S)
  (g : RingedSite.Hom (Modules.Kunneth.coefficientSite f)
    (Modules.Kunneth.coefficientSite (𝟙 S)))
  [(modulePushforward.{u} g).IsRightAdjoint]
  [Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{u} g)
    (ModuleQis.{u} (Modules.Kunneth.coefficientSite (𝟙 S)))]
  [Functor.HasRightDerivedFunctor (modulePushforwardToDerived.{u} g)
    (ModuleQis.{u} (Modules.Kunneth.coefficientSite f))]
  [DerivedAdjunction.HasPair.{u} g]

/-- Transpose of the local operator unit, with the fixed pullback unit comparison. -/
def operatorPushforwardUnit :
    DerivedCategory.Q.obj (Modules.Kunneth.coefficientGlobalSheafUnit S) ⟶
    (modulePushforwardDerived.{u} g).obj
      (Modules.Kunneth.coefficientObject f (extendedOperatorComplex f)) :=
  (moduleDerivedAdjunction.{u} g).homEquiv _ _
    (Modules.Kunneth.coefficientPullbackUnitComparison f g ≫
      DerivedCategory.Q.map (operatorUnitMap f))

/-- The normalization is an actual adjoint-transpose equation. -/
theorem operatorPushforwardUnit_spec :
    ((moduleDerivedAdjunction.{u} g).homEquiv _ _).symm
      (operatorPushforwardUnit f g) =
    Modules.Kunneth.coefficientPullbackUnitComparison f g ≫
      DerivedCategory.Q.map (operatorUnitMap f) :=
  (moduleDerivedAdjunction.{u} g).homEquiv _ _ |>.symm_apply_apply _

/-- Unit in actual RΓ of the pushed-forward operator realization. -/
def operatorGlobalUnit :
    DerivedCategory.Q.obj (Modules.Kunneth.coefficientGlobalScalarUnit S) ⟶
    (Modules.Kunneth.coefficientDerivedGlobalSections S).obj
      ((modulePushforwardDerived.{u} g).obj
        (Modules.Kunneth.coefficientObject f (extendedOperatorComplex f))) :=
  Modules.Kunneth.coefficientGlobalUnit S ≫
    (Modules.Kunneth.coefficientDerivedGlobalSections S).map (operatorPushforwardUnit f g)

/-- Transpose of the actual de Rham unit, rather than an operator-unit substitute. -/
def deRhamPushforwardUnit :
    DerivedCategory.Q.obj (Modules.Kunneth.coefficientGlobalSheafUnit S) ⟶
    (modulePushforwardDerived.{u} g).obj (DerivedPushforward.derivedComplex f) :=
  (moduleDerivedAdjunction.{u} g).homEquiv _ _
    (Modules.Kunneth.coefficientPullbackUnitComparison f g ≫ CanonicalAction.unitMap f)

theorem deRhamPushforwardUnit_spec :
    ((moduleDerivedAdjunction.{u} g).homEquiv _ _).symm
      (deRhamPushforwardUnit f g) =
    Modules.Kunneth.coefficientPullbackUnitComparison f g ≫ CanonicalAction.unitMap f :=
  (moduleDerivedAdjunction.{u} g).homEquiv _ _ |>.symm_apply_apply _

/-- Unit in actual RΓ of the pushed-forward de Rham complex. -/
def deRhamGlobalUnit :
    DerivedCategory.Q.obj (Modules.Kunneth.coefficientGlobalScalarUnit S) ⟶
    (Modules.Kunneth.coefficientDerivedGlobalSections S).obj
      ((modulePushforwardDerived.{u} g).obj (DerivedPushforward.derivedComplex f)) :=
  Modules.Kunneth.coefficientGlobalUnit S ≫
    (Modules.Kunneth.coefficientDerivedGlobalSections S).map (deRhamPushforwardUnit f g)

end Transport

section Factors

set_option backward.isDefEq.respectTransparency false

variable {S X : Scheme.{u}} (f : X ⟶ S)
  [pushforwardIsRightAdjoint : (modulePushforward.{u} (Modules.Kunneth.coefficientPushforwardHom f)).IsRightAdjoint]
  [pullbackHasLeftDerived : Functor.HasLeftDerivedFunctor
    (modulePullbackToDerived.{u} (Modules.Kunneth.coefficientPushforwardHom f))
    (ModuleQis.{u} (Modules.Kunneth.coefficientSite (𝟙 S)))]
  [pushforwardHasRightDerived : Functor.HasRightDerivedFunctor
    (modulePushforwardToDerived.{u} (Modules.Kunneth.coefficientPushforwardHom f))
    (ModuleQis.{u} (Modules.Kunneth.coefficientSite f))]
  [derivedPair : DerivedAdjunction.HasPair.{u} (Modules.Kunneth.coefficientPushforwardHom f)]

/-- Use at `a` and `b` for the left and right actual global factors of
`canonicalGlobalComparison a b T hT`. No tensor model is an input. -/
def canonicalGlobalFactorUnit :
    DerivedCategory.Q.obj (Modules.Kunneth.coefficientGlobalScalarUnit S) ⟶
    (Modules.Kunneth.coefficientDerivedGlobalSections S).obj
      ((modulePushforwardDerived (Modules.Kunneth.coefficientPushforwardHom f)).obj
        (Modules.Kunneth.coefficientObject f (extendedOperatorComplex f))) :=
  @operatorGlobalUnit _ _ f (Modules.Kunneth.coefficientPushforwardHom f)
    pushforwardIsRightAdjoint pullbackHasLeftDerived pushforwardHasRightDerived derivedPair

theorem canonicalGlobalFactorUnit_eq :
    canonicalGlobalFactorUnit f =
      Modules.Kunneth.coefficientGlobalUnit S ≫
        (Modules.Kunneth.coefficientDerivedGlobalSections S).map
          ((moduleDerivedAdjunction (Modules.Kunneth.coefficientPushforwardHom f)).homEquiv _ _
            (Modules.Kunneth.coefficientPullbackUnitComparison f
                (Modules.Kunneth.coefficientPushforwardHom f) ≫
              DerivedCategory.Q.map (operatorUnitMap f))) := rfl

end Factors

section Target

set_option backward.isDefEq.respectTransparency false

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
  [pushforwardIsRightAdjoint : (modulePushforward.{u} (Modules.Kunneth.fiberCoefficientHom a b)).IsRightAdjoint]
  [pullbackHasLeftDerived : Functor.HasLeftDerivedFunctor
    (modulePullbackToDerived.{u} (Modules.Kunneth.fiberCoefficientHom a b))
    (ModuleQis.{u} (Modules.Kunneth.coefficientSite (𝟙 S)))]
  [pushforwardHasRightDerived : Functor.HasRightDerivedFunctor
    (modulePushforwardToDerived.{u} (Modules.Kunneth.fiberCoefficientHom a b))
    (ModuleQis.{u} (Modules.Kunneth.coefficientSite (pullback.fst a b ≫ a)))]
  [derivedPair : DerivedAdjunction.HasPair.{u} (Modules.Kunneth.fiberCoefficientHom a b)]

/-- Unit in the precise target of `canonicalGlobalComparison a b T hT`.
The pushforward is along the same composite coefficient morphism. -/
def canonicalGlobalTargetUnit :
    DerivedCategory.Q.obj (Modules.Kunneth.coefficientGlobalScalarUnit S) ⟶
    (Modules.Kunneth.coefficientDerivedGlobalSections S).obj
      ((modulePushforwardDerived (Modules.Kunneth.fiberCoefficientHom a b)).obj
        (DerivedPushforward.derivedComplex (pullback.fst a b ≫ a))) :=
  @deRhamGlobalUnit _ _ (pullback.fst a b ≫ a) (Modules.Kunneth.fiberCoefficientHom a b)
    pushforwardIsRightAdjoint pullbackHasLeftDerived pushforwardHasRightDerived derivedPair

theorem canonicalGlobalTargetUnit_eq :
    canonicalGlobalTargetUnit a b =
      Modules.Kunneth.coefficientGlobalUnit S ≫
        (Modules.Kunneth.coefficientDerivedGlobalSections S).map
          ((moduleDerivedAdjunction (Modules.Kunneth.fiberCoefficientHom a b)).homEquiv _ _
            (Modules.Kunneth.coefficientPullbackUnitComparison (pullback.fst a b ≫ a)
                (Modules.Kunneth.fiberCoefficientHom a b) ≫
              CanonicalAction.unitMap (pullback.fst a b ≫ a))) := rfl

end Target

end AlgebraicGeometry.Scheme.DeRham.Kunneth
