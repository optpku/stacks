module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth.SourceLocus

/-!
# Smooth source locus of a morphism of algebraic stacks
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

#check (AlgebraicGeometry.AlgebraicStack.Smooth.sourceLocus :
  ∀ {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y], (X ⟶ Y) → AlgebraicStack.Substack.Open X)
