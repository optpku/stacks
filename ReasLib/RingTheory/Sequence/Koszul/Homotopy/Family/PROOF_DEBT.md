# Finite-family Koszul homotopies: API design and proof debt

This leaf specializes the generic contraction homotopy to standard basis
vectors and derives the homology annihilator statement for a finite family.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `KoszulComplex.Family.linearForm_basisFun` | Fixes the `Fin r` basis evaluation in the namespace consumed by the homotopy construction, avoiding repeated namespace and coercion rewrites. | `:= sorry`. |
| `KoszulComplex.Family.scalarHomotopyZero` | Uses the explicit standard basis vector to specialize the generic left-wedge homotopy to multiplication by `f i`; no homotopy is chosen existentially. | Explicit homotopy data with equality transport. |
| `KoszulComplex.Family.span_le_annihilator` | Collects the generatorwise null-homotopies into the ideal-level annihilator statement used by homology clients. | `:= sorry`. |

The family and index are explicit.  `HasHomology` remains a canonical
typeclass because it supplies the chosen homology object and comparison maps;
the annihilator containment itself is an ordinary proposition.

## Concrete-data audit

`scalarHomotopyZero` transports the generic explicit homotopy along the
basis-evaluation equality.  Its `sorryAx` is confined to that equality and
inherited homotopy law fields; the standard basis vector and component maps
are explicit.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Sequence/Koszul/Homotopy/Family.lean` have bodies exactly
`:= sorry`:

1. `KoszulComplex.Family.linearForm_basisFun`
2. `KoszulComplex.Family.span_le_annihilator`

`KoszulComplex.Family.scalarHomotopyZero` is concrete homotopy data.
