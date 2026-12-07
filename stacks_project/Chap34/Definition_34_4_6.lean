module

import Mathlib.AlgebraicGeometry.Sites.Etale
import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation
import StacksCheckRecall

-- Declarations for this item will be appended below by the statement pipeline.

universe u v

/- Definition 34.4.6: a big étale site is an explicit chosen small presentation of the
étale precoverage on schemes, with an explicit comparison to `Sch_α` of Tag 000J. -/
@[stacks 021A] #check
  (AlgebraicGeometry.SchAlphaBigSite.{u, v} AlgebraicGeometry.Scheme.etalePrecoverage :
    Type (max (u + 1) (v + 1)))
