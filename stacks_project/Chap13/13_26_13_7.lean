module

import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.RightDerived
import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.GradedPiece

/-!
# Equation 13.26.13.7

The source-facing comparison is the left-exact, T-specific owner in `ReasLib`; the generic
right-derived uniqueness comparison remains available as its construction tool.
-/

/- Equation 13.26.13.7 (`015U`): the `p`-th associated-graded piece commutes with the filtered
right-derived functor. -/
@[stacks 015U] #check @gradedPieceIso
#check @gradedPieceIso.fac
#check @gradedPieceIso.fac_app
#check @gradedPieceIso.inv_fac
#check @gradedPieceIso.inv_fac_app

/- The certificate-taking generic uniqueness comparison remains available for noncanonical
localization data. -/
#check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.GradedPiece.RightDerived.iso
#check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.GradedPiece.RightDerived.canonicalIso
