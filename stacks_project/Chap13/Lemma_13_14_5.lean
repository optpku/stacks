module

import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift
import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Shift
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.14.5

The source shift statements are supplied by the neutral derived-functor shift API.  Its public
surface is independent of the Chapter 13 presentation: source-definedness, raw pointwise values,
their shift comparison isomorphisms, and the corresponding bridges.
-/

/- Lemma 13.14.5 (1): right-derived source-definedness is invariant under shift. -/
@[stacks 05SU]
#check @CategoryTheory.Functor.RightDerived.DefinedAt.iff_shift

/- Lemma 13.14.5 (2): a pointwise right-derived value commutes with shift up to its canonical
comparison isomorphism. -/
@[stacks 05SU]
#check @CategoryTheory.Functor.RightDerived.Value.Shift.valueIso

/- Lemma 13.14.5 (3): left-derived source-definedness is invariant under shift. -/
@[stacks 05SU]
#check @CategoryTheory.Functor.LeftDerived.DefinedAt.iff_shift

/- Lemma 13.14.5 (4): a pointwise left-derived value commutes with shift up to its canonical
comparison isomorphism. -/
@[stacks 05SU]
#check @CategoryTheory.Functor.LeftDerived.Value.Shift.valueIso
