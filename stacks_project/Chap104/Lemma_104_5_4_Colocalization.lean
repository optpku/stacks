module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.Colocalization

@[expose] public section

open ComplexShape
open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open AlgebraicGeometry.GroupoidsOver

universe u

#check (AlgebraicGeometry.AlgebraicStack.DerivedLQCohFbc.colocalize_leftOrthogonal :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
      (E : DerivedLQCohFbc X),
      (derivedParasitic X).leftOrthogonal ((DerivedLQCohFbc.colocalize X hL).obj E))
