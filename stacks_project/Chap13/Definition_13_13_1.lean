module

import ReasLib.CategoryTheory.Filtration.Finite
import StacksCheckRecall

@[expose] public section

/- Definition 13.13.1 (`05RY`): the finite filtered category is the canonical full subcategory
`DecreasingFilteredObject.Finite.category 𝒜`; the reusable notation is the neutral `Filᶠ(𝒜)` from the ReasLib
finite-filtration leaf. -/
@[stacks 05RY] #check @CategoryTheory.DecreasingFilteredObject.Finite.category
@[stacks 05RY] #check @CategoryTheory.DecreasingFilteredObject.Finite.inclusion
