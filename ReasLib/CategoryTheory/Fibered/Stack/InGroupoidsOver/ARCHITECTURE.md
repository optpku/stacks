# Stacks in Groupoids over a Site

`StackOver.Groupoids J` is the specialized owner for the full sub-bicategory of
groupoid-fibred categories over `C` satisfying the stack condition for `J`.  The generic
owners remain below it: `FiberedCategoryOver.Groupoids` owns groupoid-fibred categories and
their cartesian maps, while `StackOver` owns the ordinary stack sub-bicategory.  This directory
only supplies the intersection and its bridges; it must not duplicate either neutral API.

The public route is deliberately layered:

1. `Basic` bundles the object property and gives `toGroupoids`, `toStackOver`, and the
   projection/total readouts.
2. `Hom/Construction` and `Hom/Computations` make the full-subcategory bridge explicit, so
   consumers use `Hom.lift` and `Hom.toGroupoidsMor` instead of unfolding bundled morphisms.
3. `Forgetful/*` is the coherent pseudofunctorial projection, with object, Hom-category, and
   two-cell computations kept as separate small lemmas.
4. `Equivalence`, `Isomorphism`, and `Ordinary` are convenience interfaces built on those
   owners, not second representations of a stack in groupoids.

The split matters for reuse.  The stack condition is Prop-valued, but the underlying total
category, projection, morphism, and two-cell actions are concrete data.  Hence data owners live
in the smallest neutral layer possible, and the specialized layer provides tagged projection
lemmas rather than wrapper definitions or local instance choices.  `02ZK` marks this API;
criterion, local-equivalence, and stackification files retain their source-specific tags.

Pullback is intentionally outside this root API: it needs a continuous base functor and
categorical pullbacks, so its constructor and coherence data live under
`Pullback/Pseudofunctor`.  Import that leaf when fixed-base pullback is needed, rather than
making every groupoid-stack consumer pay for its hypotheses.

The `Stackification` leaf adds a Type-valued `Presentation` because the groupoid target is itself
useful downstream data.  It is a refinement of the neutral
`Functor.IsFibered.Stackification.Presentation`: the comparison and
`CartesianBasedFunctor.IsStackification` fields are shared, and `toPresentation` forgets only the
groupoid property.  This avoids repeated elimination of the groupoid existence theorem without
creating a second stackification predicate.
