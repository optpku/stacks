module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.ProperDerivedEquivalence
import StacksCheckRecall

/-! # Lemma 85.36.5: corrected torsion-coefficient statement -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open scoped Simplicial

-- The printed Stacks statement is false: the resolution Čech nerve of a cusp surface with ℚ coefficients is a counterexample.
@[stacks 0DHN] #check
  (AlgebraicGeometry.AlgebraicSpace.Simplicial.properPlusCartesianEquivalence :
    ∀ {S : Scheme.{u}} {X : AlgebraicSpace S}
      {U : SimplicialObject (AlgebraicSpace S)}
      (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X) (ha : IsProperHypercovering a),
      DerivedCategory.Plus.CohomologyIn (Sheaf.torsion (spacesEtaleTopology X)) ≌
        DerivedCategory.Plus.CohomologyIn (EtaleCartesian.IsCartesianTorsionAbelian U))

#check AlgebraicGeometry.AlgebraicSpace.Simplicial.properPlusCartesianEquivalence_functor
#check AlgebraicGeometry.AlgebraicSpace.Simplicial.properPlusCartesianEquivalence_inverse
