# Fubini limit and colimit infrastructure

The cone and cocone sides are deliberately dual and expose the same three-layer import graph.

## Construction layers

* `Colimits/Basic.lean` owns colimit totalization transport, the product-curry equivalence, and
  the existence equivalences `hasColimit_iff_uncurry` and `hasColimit_iff`.
* `Colimits/Comparison.lean` owns `colimitIso` and `swapIso`.
* `Colimits/Computations.lean` owns vertex, leg, map, and comparison-component formulas.
* `Limits/Basic.lean`, `Limits/Comparison.lean`, and `Limits/Computations.lean` are the exact
  limit-side duals.

The historical `Colimits.lean` and `Limits.lean` paths are pure aggregates.  They remain suitable
for broad imports but do not own declarations.

## Import rule

Use `Basic` when only totalization or existence is needed.  Use `Comparison` for the canonical
iterated/total or order-swapping isomorphisms; it transitively exposes `Basic`.  Add `Computations`
only when simplifying vertices, cone/cocone legs, or components of those isomorphisms.  The 002M
source facade therefore imports the two `Comparison` leaves and does not pull in computation
lemmas.

This ordering keeps the reusable universal-property layer independent of chosen limit/colimit
objects, while the comparison layer adds those choices and the final layer adds rewriting API.
