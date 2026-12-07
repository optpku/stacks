module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf.Descent

/-!
# Quotient sheaves of pre-relations on algebraic spaces

This chapter-facing module retains the established universe-raised sheaf names
as aliases for the canonical algebraic-space sheaf API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check @uliftSheaf_isSheaf
#check @uliftSheaf
#check @uliftSheaf_obj
#check @uliftSheafMap
#check @uliftSheafMap_hom

end AlgebraicGeometry.AlgebraicSpace
