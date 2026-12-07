# Regular blowup-chart presentations: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `AffineBlowupChart.Presentation.Tuple.map_bijective_of_isH1RegularSequence` | Attaches bijectivity to the already explicit tuple presentation map. The source's positive-length family is represented by `Fin (r + 1)`, and `H1` regularity is the weakest regularity hypothesis used by the statement. |

The quotient, relation ideal, and map remain owned by
`AffineBlowupChart.Presentation`; this leaf adds only the regularity theorem.
It does not obtain an inverse map through `Function.Bijective` or duplicate the
quotient construction.

## Exact proof-unit manifest

The sole declaration in
`ReasLib/RingTheory/ReesAlgebra/BlowupChart/Presentation/Regularity.lean` has
body exactly `:= sorry`:

1. `AffineBlowupChart.Presentation.Tuple.map_bijective_of_isH1RegularSequence`
