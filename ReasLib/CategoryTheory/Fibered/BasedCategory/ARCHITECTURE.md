# Based-category boundary

`BasedCategory` is the neutral carrier for a category equipped with a strict projection to a base.
It is deliberately weaker than `FiberedCategoryOver`: the carrier and projection are data, while
fibredness and groupoid-fibredness are properties supplied by separate owners.

## The `ofFunctor` rule

`BasedCategory.ofFunctor p` is the canonical wrapper for an existing functor `p`.  Its projection
has the shared instance in `BasedCategory/Fibered`
`BasedCategory.ofFunctor.projectionIsFibered`, so `[p.IsFibered]` is available for the wrapper
without a consumer-local `letI`.  The more specific
`BasedCategory.ofFunctor.projectionInGroupoids` remains in `InGroupoids/Cartesian` and extends
the same boundary; it is not a competing projection definition.

The instance has its own leaf because `BasedCategory.Basic` owns only neutral data and should not
force every consumer to import the fibredness predicate.  Putting the bridge in a slice or a
chapter file would instead make typeclass search depend on an application import and would hide a
necessary hypothesis from public `#check` signatures.

## Neutral versus bundled actions

`BasedFunctor` owns strict maps over the base, their projection isomorphism, and fibre actions.
`CartesianBasedFunctor` adds preservation of strongly cartesian arrows.  A construction should
start at the lowest of these levels that expresses its hypotheses; `FiberedCategoryOver` is a
convenience specialization for fixed-universe bicategorical consumers.

The native category instance of a pseudo-pullback or a co-Grothendieck model is retained by its
owner.  Rewrapping the same projection through `ofFunctor` can create a definitionally different
category instance, so consumers should use the named bridge/computation API rather than rebuild a
local category or instance.
