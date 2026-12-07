# Comparison of universal first-order thickenings: proof debt

## API classification

The comparison is expressed using the generic `Algebra.Extension.Equiv`
structure rather than a naked algebra equivalence plus a commuting equation.
`existsEquiv` and `equiv_eq` expose the existence and uniqueness components
separately, so downstream arguments may consume only the part they need.

## Exact proof-unit manifest

There are no `sorry` proof units in `Comparison.lean`.  The existence theorem
constructs mutually inverse algebra maps from the two universal lifting
properties, and uniqueness follows from uniqueness of those maps.

`existsEquiv` deliberately returns `Nonempty (P.Equiv Q)`: it records a
proposition-valued existence result and is not used to choose concrete data.
Consumers that transport structures should accept an explicit `P.Equiv Q`.
