module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Definition 65.6.3: for algebraic spaces `F`, `F'` over a scheme `S`, a morphism
`f : F ⟶ F'` of algebraic spaces over `S` is a transformation of functors from `F`
to `F'`. -/
@[stacks 0260] #check (fun {S : AlgebraicGeometry.Scheme.{u}}
  (F F' : AlgebraicGeometry.AlgebraicSpace S) => (F ⟶ F'))
