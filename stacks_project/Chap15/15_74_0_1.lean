module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed
import StacksCheckRecall

/-!
# Derived tensor/internal-Hom adjunction

The canonical tensor–`RHom` adjunction is stated for every commutative ring as a proposition.
The separate comparison with an ambient internal Hom keeps its tensor model explicit.

@stack 0A63
-/

@[expose] public section

/- Equation 15.74.0.1 for the canonical module `RHom`, without selected closed data.
This existence theorem does not select data from its deferred proof. -/
@[stacks 0A63 "derived tensor/internal-Hom adjunction"]
#check @CategoryTheory.DerivedCategory.InternalHom.RHom.exists_tensorAdjunction

/- The separate ambient internal-Hom adjunction requires its explicit tensor model. -/
#check @CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed.adjunction

/- The two orientations of the induced Hom equivalence. -/
#check @CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed.homEquiv
#check @CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed.uncurryEquiv
