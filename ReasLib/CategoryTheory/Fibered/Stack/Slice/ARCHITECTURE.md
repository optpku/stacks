# Slice presentations of stacks

The slice directory keeps three mathematically distinct carriers separate:

* `StackOver.Localization.Localized` is the bicategory of stacks on the slice site;
* `StackOver.Localization.OverSlice` is a full-subbicategory of neutral strict-slice objects
  whose domains satisfy the stack predicate;
* `StackOver.Localization.StackSlice` is the strict slice internal to stacks over the base site.

The first two have the same structural projection but different ownership of the stack witness.
`StackSlice` additionally requires a sheaf proof for the representing object.  That proof is a
real input to the carrier and is not hidden in a global instance.  `OverSlice.stack` is only a
named re-bundling of an existing witness, so it does not create a second stack object.

## Reuse and comparisons

`Basic.lean` owns carriers and projections.  `Presentation/*` owns the canonical map between the
strict-slice presentations, while `Equivalence/*` and `ExtendRestrict/*` own equivalences and their
objectwise formulas.  A consumer should import the smallest leaf matching its route; the aggregate
files preserve stable paths for Chap08 recalls.  Fixed universe binders occur only at the bundled
carrier boundary, where they record an actual codomain and are not extra mathematical assumptions.

The source-facing slice labels use `04WV`.  The tags identify the same owner chain rather than
creating aliases for the textbook packaging.
