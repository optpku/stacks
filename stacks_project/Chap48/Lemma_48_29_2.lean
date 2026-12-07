module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.FundamentalClass
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped AlgebraicGeometry

universe u

/- Lemma 48.29.2: for an lci morphism factored as an immersion followed by a proper
smooth morphism, there is a fundamental-class map from the locally indexed top exterior
power of relative differentials to the relative dualizing module. On each clopen
degree locus, its stalk at `x` is an isomorphism exactly when `f` is smooth at `x`. -/
@[stacks 0E9Z] #check
  AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek.existsFundamentalClass
