module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.LowerShriek.Affine
import StacksCheckRecall

open ComplexShape
open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ModulesOnCategory

universe u

/- Lemma 104.8.3: For an algebraic stack and a flat-fppf derived object with
quasi-coherent cohomology, the canonical derived tensor comparison map of its
lower-shriek image is an isomorphism for every morphism of affine objects. -/
@[stacks 0H15] #check
  (AlgebraicGeometry.AlgebraicStack.flatFppfLowerShriek_affineComparison_isIso :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
      (K : DerivedQCohFlatFppf X) {x x' : affineSite X} (f : x ⟶ x'),
      IsIso
        ((chaoticComparison.{u + 1, u, u} (affineStructureSheaf X) f).app
          ((restrictLowerShriekToAffine X hL).obj K)))
