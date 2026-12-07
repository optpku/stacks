# Universal first-order thickenings and unramifiedness: proof status

## API classification

The concrete comparison map is owned independently by
`KaehlerDifferential.tensorMapBaseChange`. This leaf proves three atomic
consequences of universality:

1. every derivation of the base extends uniquely to the thickening;
2. the source of the thickening is formally unramified over the base;
3. the tensor-extended Kaehler comparison map is bijective.

None of these conclusions requires a separate formal-unramifiedness
assumption on the target algebra.

## Exact proof-unit manifest

There are no `sorry` proof units in `Unramified.lean`.

`existsUniqueDerivation` is proved by applying the universal lifting property
to a trivial square-zero extension. The Kaehler comparison has an explicit
inverse obtained from that unique derivation. Formal unramifiedness follows by
specializing the comparison to the identity base and reflecting zero across
the square-zero quotient.

The three public theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`; none depends on `sorryAx`.
