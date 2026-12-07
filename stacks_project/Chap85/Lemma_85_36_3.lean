module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.ProperCohomologicalDescent
import StacksCheckRecall

/-! # Lemma 85.36.3: corrected torsion-coefficient statement -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open scoped Simplicial

-- The printed Stacks statement is false: the resolution Čech nerve of a cusp surface with ℚ coefficients is a counterexample.
@[stacks 0DHL] #check
  (AlgebraicGeometry.AlgebraicSpace.Simplicial.properPlusDerivedUnit_app_isIso :
    ∀ {S : Scheme.{u}} {X : AlgebraicSpace S}
      {U : SimplicialObject (AlgebraicSpace S)}
      (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)
      (ha : IsProperHypercovering a)
      (K : DerivedCategory.Plus (Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1})),
      DerivedCategory.Plus.cohomologyIn (Sheaf.torsion (spacesEtaleTopology X)) K →
      IsIso ((EtaleDerived.plusDerivedUnit a).app K))

#check AlgebraicGeometry.AlgebraicSpace.Simplicial.properPlusDerivedUnit_isIso
