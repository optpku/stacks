# Stacks in Setoids: API ownership

`StackOver.Setoids J` is the proof-selected full subbicategory of
`StackOver.Groupoids J`.  The groupoid-stack layer owns the ambient stack, morphism, and
two-fibre-product data; this directory owns only the additional thin-fibre membership proof and
the views which retain it.

The public route for consumers is deliberately short:

1. import `Basic` for objects and projections;
2. import `Hom/Construction` or `Forgetful` for the setoid-fibred `1`- and `2`-cell views;
3. import `TwoFibreProduct` (or a smaller pseudofunctor leaf) for the specialized pullback API.

`toSetoids.pseudofunctor` is the canonical owner of the forgetful action.  The ordinary
`toSetoids.functor` and named `Hom₂` projections are computation bridges, not independent
constructions.  Likewise, `isoOfSetoids` and `Hom.asEquivalenceOf` lift existing ambient data;
they must not select new quasi-inverses or coherence data.

The anonymous `CoeOut` instances in `Basic` are elaboration plumbing, not mathematical owners;
they intentionally have no `stacks` tag.  Public rewriting should use the named `toSetoids`,
`toGroupoids`, and `toBasedCategory` readouts instead.

For two-fibre products, the neutral/groupoid construction owns the non-`Prop` carrier,
projections, comparison, and cone.  The setoid layer adds a thin-fibre proof and exposes the
setoid-facing readouts.  This keeps later applications able to import one small leaf without
duplicating a second generic pseudo-pullback API.  The `02ZK` tags identify the bundled-stack
2-category interface; `0433`/`0434` record the finer setoid and two-fibre-product refinements.
