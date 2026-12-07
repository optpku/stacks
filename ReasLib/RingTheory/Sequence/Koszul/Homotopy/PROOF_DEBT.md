# Koszul contraction homotopies: API design and proof debt

This leaf turns the contraction--wedge identity into a canonical null-homotopy
for scalar multiplication on a Koszul complex.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `KoszulComplex.leftWedgeHomotopyComponent` | Defines every degreewise homotopy component by the already-owned left-wedge morphism; the complex-shape relation performs only reindexing. | Transparent data view. |
| `KoszulComplex.leftWedgeHomotopyComponent_apply` | Gives the canonical successor-degree component formula used by computations. | `:= sorry`. |
| `KoszulComplex.leftWedgeNullHomotopy` | Packages those explicit components with Mathlib's canonical null-homotopy constructor. | Transparent homotopy data. |
| `KoszulComplex.smulId_eq_nullHomotopicMap` | Identifies the endpoint map produced by the components with multiplication by `phi e`. | `:= sorry`. |
| `KoszulComplex.scalarHomotopyZero` | Transports the explicit left-wedge homotopy along the preceding endpoint equality, providing the source-facing homotopy to zero. | Explicit homotopy data with a Prop endpoint equality. |

The element `e` is explicit because it determines both the scalar and the
homotopy.  No existence theorem chooses homotopy components.  The ring and
module universes remain independent.

## Concrete-data audit

The component function and null-homotopy are explicit.  `scalarHomotopyZero`
uses `Homotopy.ofEq` only to align its source endpoint with scalar
multiplication; its component maps come from left wedge.  Its `sorryAx`
therefore lies in the endpoint equality and inherited complex law fields, not
in a selected homotopy function.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Sequence/Koszul/Homotopy.lean` have bodies exactly
`:= sorry`:

1. `KoszulComplex.leftWedgeHomotopyComponent_apply`
2. `KoszulComplex.smulId_eq_nullHomotopicMap`

The component family and two homotopy declarations are concrete data views.
