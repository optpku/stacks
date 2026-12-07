module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.TotalLeftDerived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived
import StacksCheckRecall

@[expose] public section

/-
Definition 24.28.2 (tag 0FTG): derived tensoring is the total left-derived functor of the
fixed-bimodule tensor source. The first check is the reusable algebraic DG owner. The second
checks geometric derived pullback on the intrinsic DG derived categories, with left
derivability supplied explicitly.
-/
@[stacks 0FTG "derived tensor product of DG modules"]
#check @DifferentialGradedBimodule.Tensor.derivedFunctor

@[stacks 0FTG "derived pullback"]
#check @RingedSite.Hom.DGModule.derivedPullback

#check @DifferentialGradedBimodule.Tensor.derivedCounit
#check @CategoryTheory.Functor.Homotopy.LeftDerived.counit
