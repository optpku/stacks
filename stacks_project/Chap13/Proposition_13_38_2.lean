module

import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability.SmallSet
import StacksCheckRecall

@[expose] public section

/-!
# Proposition 13.38.2

Brown representability for compactly generated triangulated categories is exposed through the
neutral small-coproduct functor-level API.
-/

namespace CategoryTheory.Functor.Brown.SmallSet

/- Proposition 13.38.2 (`0A8G`): the left-adjoint criterion. -/
@[stacks 0A8G] #check @isLeftAdjoint_ofCompactGeneration

/- Exactness of a Brown right adjoint. -/
#check @hasTriangulatedRightAdjoint_ofCompactGeneration

end CategoryTheory.Functor.Brown.SmallSet
