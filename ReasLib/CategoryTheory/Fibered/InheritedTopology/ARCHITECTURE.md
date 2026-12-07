# Inherited topology architecture

Inherited topologies turn strongly cartesian arrows of a fibration into covering data.  The
implementation has two mathematically different entry points, and keeping them distinct avoids
both over-generalization and false assumptions.

## Generic owner versus topology specialization

`Fibered.InheritedPrecoverage` is the generic owner.  It accepts an arbitrary precoverage and asks
for pullback data exactly in the leaves whose construction uses it.  The resulting continuity,
cocontinuity, and projection statements are reusable for a pretopology that is not yet known to be
a Grothendieck topology.

`Fibered.InheritedTopology` specializes that owner to a `GrothendieckTopology`.  In this case the
fibration itself supplies the cartesian cover lifts.  Consequently the topology-specialized
instances in `InheritedTopology/Morphism` do **not** require the artificial assumption
`J.toPrecoverage.HasPullbacks`.  Reintroducing that assumption would make a true statement
unusable for ordinary sites and would duplicate the generic construction at the wrong level.

## Comparison direction

The direct comparison is built from Mathlib's canonical
`Functor.CocontinuousPullback.comparison`.  `morphismOfTopoiIn` and its inverse-image readouts are
thin adapters around that comparison; they do not define another sheaf pullback.  This gives
downstream users a stable formula while retaining the exact source and target topology in the
type.

The hypotheses on the two projections are intentionally asymmetric: continuity needs both
fibrations, whereas cocontinuity only needs the source fibration.  This reflects the direction of
the cartesian lift used in the proof and is part of the statement's meaning, not an elaboration
artifact.

## Import rule

Use `InheritedPrecoverage` leaves for generic sites and `InheritedTopology` leaves for the
Grothendieck specialization.  Do not import a chapter file or recreate a local continuity
instance.  If a new result needs a stronger pullback hypothesis, add it to the generic owner and
derive the topology specialization instead of strengthening every topology-facing statement.
