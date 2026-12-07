# Mixed power-series data: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `FieldExtension.PBasis.pbasisComplementField` | Names the coefficient field obtained by adjoining exactly the basis elements outside `J`; keeping `J` explicit is essential for directed intersections. |
| `FieldExtension.PBasis.mixedPowerSeriesPolynomialRing` | Gives the ambient `k[[X_σ]][Y_τ]` construction a stable type-level owner without introducing chapter notation. |
| `FieldExtension.PBasis.pthPowerMixedSubringModel` | Separates the fresh-variable presentation ring from its image in the ambient ring, so injectivity and finiteness can be stated independently. |
| `FieldExtension.PBasis.pthPowerMixedSubringToAmbient` | Exposes the actual Frobenius/expand comparison map explicitly rather than hiding it behind a range existence statement. |
| `FieldExtension.PBasis.pthPowerMixedSubring` | Defines the intrinsic mixed subring as the range of the explicit presentation map. |
| `FieldExtension.PBasis.pthPowerMixedFractionSubfield` | Uses the canonical fraction-ring map and its field range to place every branch in one ambient fraction field. |

The two local decidable-equality instances in the presentation map are
confined to the explicit multivariable expand construction. The ambient
`IsDomain` instance of the fraction-subfield definition is an explicit input,
so this data leaf does not install a competing domain proof.

All six declarations have explicit bodies. Their `#print axioms` results use
only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
There are no `:= sorry` proof units in
`ReasLib/FieldTheory/PBasis/MixedPowerSeries.lean`.
