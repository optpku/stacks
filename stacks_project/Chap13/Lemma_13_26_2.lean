module

import ReasLib.CategoryTheory.Filtration.IntervalSplit.Injective
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.26.2

The interval-presentation predicate packages integers `a ≤ b`, an injective family indexed by
`Set.Icc a b`, and an isomorphism to the canonical interval-split finite filtered object.  Its
canonical filtration has stage `F^p` equal to the tail biproduct on indices `n ≥ p`, so this is
precisely the formal version of the presentation in the source.
-/

namespace CategoryTheory.DecreasingFilteredObject.IntervalSplit

/- Lemma 13.26.2 (`05TP`): a finite filtered object is filtered injective if and only if it has
an injective interval presentation. -/
@[stacks 05TP] #check @FilteredInjective.iff_hasPresentation

/- The canonical predicate owning the interval endpoints, injective summands, and filtered
isomorphism occurring in the statement. -/
#check @HasInjectivePresentation

/- Each filtration stage of the canonical model is injective when its interval components are
injective. -/
#check @Stage.injective

/- The canonical interval-split instance equips the object with filtered injectivity when its
components are injective. -/
#check @filteredInjective

end CategoryTheory.DecreasingFilteredObject.IntervalSplit
