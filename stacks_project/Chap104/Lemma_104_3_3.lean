module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.LowerShriek.QuasiCoherent

/-!
# Lemma 104.3.3

For a quasi-coherent module on the lisse-étale or flat-fppf site of an algebraic
stack, every cohomology sheaf of derived lower shriek is locally quasi-coherent
and has the flat base change property.
-/

open ComplexShape
open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory

universe u

/- Lemma 104.3.3 (1): cohomology of derived lower shriek of a quasi-coherent
lisse-étale module is locally quasi-coherent and has flat base change. -/
@[stacks 07B3] #check
  (AlgebraicGeometry.AlgebraicStack.lisseEtaleModuleLowerShriek.homology_mem_lqcohFbc :
    ∀ {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [(AlgebraicGeometry.AlgebraicStack.lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
      (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
        (HomotopyCategory.quasiIso
          (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ)))
      (H : SheafOfModules.{u} (lisseEtaleStructureSheaf X))
      [H.IsQuasicoherent] (p : ℤ),
      lqcohFbc X (lisseEtaleModuleLowerShriek.homology X hL H p))

/- Lemma 104.3.3 (2): cohomology of derived lower shriek of a quasi-coherent
flat-fppf module has locally quasi-coherent étale restriction with flat base change. -/
@[stacks 07B3] #check
  (AlgebraicGeometry.AlgebraicStack.flatFppfModuleLowerShriek.homology_mem_lqcohFbc :
    ∀ {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [(AlgebraicGeometry.AlgebraicStack.flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
      (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
        (HomotopyCategory.quasiIso
          (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
      (H : SheafOfModules.{u} (flatFppfStructureSheaf X))
      [H.IsQuasicoherent] (p : ℤ),
      FppfModules.lqcohFbc X (flatFppfModuleLowerShriek.homology X hL H p))
