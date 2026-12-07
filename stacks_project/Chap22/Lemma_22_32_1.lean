module

public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Derived.Complexes
import StacksCheckRecall

@[expose] public section

/- The actual K-injective sufficient-condition branch of 09LK. These constructions
retain the supplied functorial resolution; they do not assert the general criterion
from underlying source-definedness alone. -/
#check @DifferentialGradedCategory.Representable.Complexes.hasDerivedFunctor
#check @DifferentialGradedCategory.Representable.Complexes.functor
#check @DifferentialGradedCategory.Representable.Complexes.underlyingIsRightDerivedFunctor
#check @DifferentialGradedCategory.Representable.Complexes.forgetIso
