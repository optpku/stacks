# Diagonal comparison architecture

The diagonal comparison is the equivalence between relative inertia and the inertia of a based
functor.  It is organized around one neutral comparison rather than separate unit/counit formulas
for each typed fibration.

## Owner chain

```text
RelativeInertia.diagonalComparison
  -> Unit / Counit
  -> inverse and objectwise computations
  -> Equivalence and typed specialization
```

`Comparison/Construction/Basic.lean` owns the object-level and component-level comparison data;
`Comparison/Construction/Naturality.lean` assembles those owners into the comparison functor and
the bundled based functor, and owns `map.comm`/`map.naturality`.  The old
`Comparison/Construction.lean` path is a pure aggregate.  `Comparison/Construction/Computations.lean`
owns the projection readouts and is re-exported by the compatibility aggregate
`Comparison/Computations.lean`.  `Unit`
and `Counit` own the two comparison isomorphisms and their defining equations.  `Inverse` packages
the quasi-inverse only after those maps are available; `Equivalence` records the reusable
`IsEquivalence` facts.  This ordering keeps the actual object and arrow formulas independent of a
chosen equivalence witness.

The cross-leaf object owner is the neutral
`BasedFunctor.RelativeInertia.diagonalComparisonObj` datum.  It realizes the pair `(A.obj, A.aut)`
in the diagonal self-intersection and carries no alternate implementation meaning.  The generic
assembly helper remains private; the bundled owner is exposed because Lean private declarations
cannot be referenced from a sibling module.  Consumers should prefer the bundled comparison and
its readouts, while using `diagonalComparisonObj` only when an object-level construction is
actually required.

The inverse is intentionally a separate owner.  A consumer proving an objectwise identity needs
the canonical comparison or one of its `Iso` components, not a `Classical.choice` inverse.  A
consumer that really needs an equivalence can import `Equivalence` and obtain the same inverse
through the standard category-theoretic API.

## Why objectwise computations are public

The useful downstream statements are not merely that the comparison is an equivalence.  They are
the projections of its components to the base, the underlying object, and the chosen automorphism,
plus both forward and inverse `IsHomLift` witnesses.  These are exposed in the `Computations` leaves
under each of `Comparison`, `Unit`, `Counit`, and `Inverse`.  They are equations/specifications of
existing data, not wrapper definitions, so rewriting does not depend on implementation details.

The forward and inverse APIs are kept symmetric.  Omitting the inverse readouts forces downstream
proofs to unfold an `Iso` or invoke proof-irrelevant transport, which is a sign that the API is at
the wrong abstraction level.

For morphisms, `RelativeInertia.diagonalComparison.map.comm` exposes the canonical `CommSq`
specialization of `PseudoPullback.comm`, while `map.naturality` exposes its equation-oriented,
reassociated form.  These declarations live in the focused `Construction.Naturality` leaf, so a
downstream proof that only rewrites the comparison square need not import the projection readout
layer.  Downstream code can therefore compose squares or rewrite the intertwining equation without
expanding either pseudo-pullback morphisms or the private comparison constructor.

## Generalization and specialization

The comparison owner assumes only a based functor over the base category.  Cartesian or stack
properties are added in later leaves as preservation statements.  A typed specialization may
provide an instance when the property is canonical, but it must reuse the neutral comparison and
never create a competing diagonal object.  Universe-max binders in the typed bridges stabilize the
bundled presentation and should not be propagated into neutral statements.

The fixed fibred and groupoid-fibred inverse computation leaves deliberately state their
right-hand sides using the neutral `BasedFunctor.RelativeInertia.diagonalComparison.inverse`
owner and the corresponding `toBasedFunctor` projection. This is a transparent specialization
boundary, not a missing alias: the typed inverse contains no second `innerIso` datum. If repeated
downstream use eventually requires a typed `innerIso`, it must be introduced as a genuine typed
data owner with its own preservation specification, rather than as a thin synonym for the neutral
construction.

## Import routing

Use `Comparison` for the comparison data, `Unit`/`Counit` for one-sided component equations,
`Inverse` for explicit inverse formulas, and `Equivalence` only when typeclass search for an
equivalence is required.  The aggregate `DiagonalComparison.lean` is a recall entry point, not the
preferred dependency of a focused proof.
