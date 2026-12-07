# Isomorphism two-fibre-product architecture

The isomorphism object in Lemma 8.2.5 is modeled as a based pseudo-pullback over a common base.
This is a semantic choice, not a presentation detail: an ordinary pullback of total categories
would also allow an isomorphism covering a nonidentity base isomorphism, while the source object is
vertical over the fixed object `U`.

## Owner and computational model

`FiberedCategoryOver.TwoFibreProduct.Isomorphism` owns the source, its projections, the relative
diagonal, and the paired Yoneda maps.  The source retains the native category instance of the
nested pseudo-pullback.  Rebuilding it through a generic `ofFunctor` would re-infer a category on
the same carrier and make equivalence and fibre statements depend on a definally different owner.

The canonical discrete-Grothendieck representative is a computational model of that source, not a
second mathematical definition.  The `collapse` leaves split the equivalence into section,
element, inverse, unit, counit, and presheaf-isomorphism data.  This lets a consumer use a pointwise
formula without importing or unfolding the entire equivalence.

## Universe and naming boundary

The presheaf side uses a universe lift.  Its object is therefore namespaced as
`presheafULift.fiberObjectIso`: the namespace records the source of the lift and keeps the public
name short.  The old flat `presheafFiberObjectIso` spelling obscured that ownership and encouraged
long declaration names in downstream code.

## Review rule

Keep the based pseudo-pullback statement as the source-facing bridge, but place any theorem that
uses only the relative diagonal, Yoneda map, or discrete-fibration property in the corresponding
neutral owner.  Add a new specialization only when it provides a real endpoint or a computation
that cannot be expressed at the neutral level.
