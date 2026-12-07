# Fixed-Base Pullback of Groupoid Stacks

The neutral pullback of groupoid-fibred categories is owned by
`FiberedCategoryOver.Groupoids.Pullback`.  This directory lifts that action through the
stack-in-groupoids full sub-bicategory after proving the local stack condition.  The resulting
owner is `StackOver.Groupoids.Pullback.pseudofunctor J K u`; `04WD` is the tag family for its
construction and readouts.

The modules separate four layers which downstream proofs use differently:

1. `Construction` proves closure on a precoverage/site and packages the fixed-base
   pseudofunctor.
2. `Action/Construction` owns `map`, `map₂`, and the Hom functor.
3. `Action/Underlying`, `Ambient`, `Objects`, and `Components` expose concrete object,
   morphism, and two-cell computations without asking users to unfold the full-subcategory
   lift.
4. `Comparison` records the identity/composition comparisons and the factorization through the
   ambient groupoid-fibred pseudofunctor.

This is intentionally not an alternative generic pullback API.  The general categorical
pullback data stays in the neutral owner; this layer is exactly the extra descent closure and
coherence needed for stacks.  The explicit hypotheses on `u` (pullbacks, preservation, and
continuity) remain parameters because they describe a particular base-change situation, not
canonical global instances.  Keeping object and two-cell readouts fine-grained also avoids
proof-local `letI` choices and gives later chapters stable rewrite points.
