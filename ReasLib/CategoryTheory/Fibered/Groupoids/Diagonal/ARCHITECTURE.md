# Groupoid-fibred diagonal architecture

The diagonal API follows the same owner order as the neutral pseudo-pullback API:

```text
Construction -> Computations
            -> Equivalence
```

`Construction` owns the canonical `Hom.diagonal` universal lift, its universal comparison, and the
two projection isomorphisms.  These are Type-valued data and are the only diagonal owners.

`Computations` records the forward and inverse vertex components of `fstIso` and `sndIso`.  It
does not unfold the selected lift or construct another comparison isomorphism.

`Equivalence` adds the fibrewise and fully-faithful criteria.  Its canonical conclusion is
`BasedFunctor.IsEquivalence (toBasedFunctor (Hom.diagonal F))`, the fixed-morphism property used
throughout the shared library; consumers that need a bicategorical equivalence can use the generic
packaging bridge without proving an equality to its forward morphism.  This is the only layer that
imports the categorical-pullback diagonal notation and fibrewise-equivalence criterion, keeping a
consumer interested only in the map or its projection formulas independent of the criterion
machinery.

The unsuffixed `Groupoids.Diagonal` module is intentionally a pure aggregate.  The parent
`Groupoids` aggregate exports it for discoverability, while focused consumers should choose the
smallest leaf.
