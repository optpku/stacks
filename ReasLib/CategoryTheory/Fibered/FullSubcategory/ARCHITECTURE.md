# Full-subcategory architecture

This directory separates three questions that textbook prose often combines: whether an object
property is stable under cartesian pullback, whether the restricted projection is a stack, and
whether the restriction gives a small model of the original stack.

## Property layer

`ObjectProperty.IsStableUnder.CartesianPullback` is choice-free and quantifies over strongly
cartesian arrows.  Its canonical-cleavage companion is only a bridge for reindexing notation.
Fiberwise locality is likewise a predicate on the iso-closure of the property, so the result is
independent of representatives and of the cleavage used to compute pullbacks.

The topology-free theorem `ObjectProperty.FullSubcategory.isFibered` is kept below
`isStackOnSite`.  This prevents a reusable fibredness fact from acquiring a topology parameter
merely because its first application occurs in a stack argument.

## Small-model layer

`StackOver.SmallModel` stores the selected object property, its smallness, stackness of the
restriction, and essential surjectivity of the inclusion.  From that one datum, `source` and
`inclusion` expose the bundled stack and the actual based inclusion, with projection, total
category, and equivalence readouts.

The existence theorem returns `Nonempty SmallModel` because essential smallness only asserts that
some representative subcategory exists.  The public API deliberately does not choose an inverse
functor or one representative for every ambient object: such data is noncanonical and would force
unrelated consumers to depend on a global choice.  Once a consumer has a `SmallModel`, all its
deterministic projections are concrete and do not invoke fresh choices.

The `04TU` and `03ZZ` attributes follow these two owner chains.  They make the reusable predicates,
data, and structural readouts discoverable from the source results without introducing numbered
aliases or a chapter dependency.
