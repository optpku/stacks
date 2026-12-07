module

public import ReasLib.AlgebraicGeometry.WeilCohomology.CycleClass.ClosedSubscheme
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

/- Lemma 45.14.4 -/
@[stacks 0FII] #check @WeilCohomology.CycleClass.closedSubscheme_mul_eq_zero
