module

import ReasLib.CategoryTheory.Filtration.Derived.Bounded.Relations
import StacksCheckRecall

@[expose] public section

/- Definition 13.13.7 (`05S4`): bounded finite-filtered derived categories are full subcategories
cut out by the standard t-structure after derived associated graded. -/
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.property
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Minus.property
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Bounded.property
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.Category
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Minus.Category
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Bounded.Category

/- Membership, the two-sided intersection, and canonical inclusions are the reusable API around
the three category owners. -/
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.mem_iff
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Minus.mem_iff
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Bounded.mem_iff
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Bounded.property_eq_inf
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.inclusion
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Minus.inclusion
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Bounded.inclusion
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Bounded.ToPlus.inclusion
@[stacks 05S4] #check @CategoryTheory.DecreasingFilteredObject.FiniteDerived.Bounded.ToMinus.inclusion
