# Comparison construction architecture

The comparison owner is split by dependency and use site:

```text
Basic -> Naturality -> Computations
  \--------> Construction (aggregate)
```

- `Basic.lean` owns the component-level pseudo-pullback data and the single neutral
  `BasedFunctor.RelativeInertia.diagonalComparisonObj` owner needed by sibling modules.
- `Naturality.lean` assembles the private morphism/functor map, defines
  `BasedFunctor.RelativeInertia.diagonalComparison`, and exposes `map.comm` plus the reassociated
  `map.naturality` equation.
- `Computations.lean` exposes base, first/second projection, and forward/inverse inner-automorphism
  readouts, together with `diagonalComparison.obj_eq`, which identifies the bundled object map
  with `diagonalComparisonObj`. It imports `Naturality`, so a projection client never needs to
  unfold the private assembly.

`Construction.lean` remains the compatibility aggregate for `Basic` and `Naturality`; the sibling
`Comparison/Computations.lean` path remains the compatibility aggregate for the computation leaf.
There is no second comparison object or map owner. The public object owner is concrete diagonal
data; downstream code should still use the bundled comparison and its readout API whenever possible.
