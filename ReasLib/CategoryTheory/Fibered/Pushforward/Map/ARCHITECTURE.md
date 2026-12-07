# Pushforward map architecture

The map layer separates localization data from proof-only certification and from later
functoriality.

## Owner chain

1. `sourceMapTransform` is the cospan-level concrete action.  It reuses Mathlib's categorical
   pullback map, so component formulas are inherited rather than reimplemented.
2. `sourceMap` is the induced functor between prelocalized pushforward categories.  Its object,
   morphism, projection, verticality, and strongly-cartesian readouts are the main computational
   API.
3. `Functor.Pushforward.map` is the localization lift.  It takes
   `sourceMap.inverts u F` as a Prop argument; this keeps unfinished inversion proofs out of the
   non-Prop localization data.  `map.ofInversionChoice` is the thin bridge for a caller that has a
   reusable proof family.
4. `Map/TwoCell` supplies natural transformations, while `Map/Fibered` and its groupoid
   specialization add endpoint projection/fibredness certificates.  These are distinct from the
   raw map because their hypotheses and result owners are stronger.

`ProjectionChoice`, `MapInversionChoice`, and `InversionChoice` certify constructions; they do
not contain replacement maps.  The actual maps remain projections of the explicit localization
lift.  This distinction is important for `#print axioms` audits and for comparing two proof
presentations without changing object-level data.

## Consumer routing

Use `Map` for object/map formulas, `Map/TwoCell` for `2`-cell action, `Map/Fibered` for bundled
fibred categories, and `Hom` for the induced Hom-category equivalence.  Importing the
`Pseudofunctor` aggregate is unnecessary for a proof that only rewrites a source-map component.
