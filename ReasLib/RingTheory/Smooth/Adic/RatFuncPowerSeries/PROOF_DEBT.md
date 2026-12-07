# Rational-function power-series shift: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RatFunc.PowerSeriesShift.polynomialMap` | Defines the explicit polynomial substitution `X |-> C(t) + X` before localization. |
| `RatFunc.PowerSeriesShift.polynomialMap_isUnit` | Isolates the denominator-unit certificate required by the localization universal property. |
| `RatFunc.PowerSeriesShift.map` | Owns the induced localization map from the rational-function field. |
| `RatFunc.PowerSeriesShift.map_X` | Fixes the map by its value on the distinguished rational-function generator. |
| `RatFunc.PowerSeriesShift.formallySmoothForAdic` | States the example's adic formal-smoothness property under the perfect-closure hypotheses. |

The construction is split before and after localization so denominator
invertibility remains a Prop theorem rather than being hidden in the map's
statement. `polynomialMap` has no `sorryAx`. The localization map currently
inherits `sorryAx` through the unit certificate consumed by Mathlib's canonical
`IsLocalization.lift`; its forward behavior is exposed by `map_X`, and no
unrelated rational-function-field isomorphism is chosen.

## Exact proof-unit manifest

The following three declarations in
`ReasLib/RingTheory/Smooth/Adic/RatFuncPowerSeries.lean` have bodies exactly
`:= sorry`:

1. `RatFunc.PowerSeriesShift.polynomialMap_isUnit`
2. `RatFunc.PowerSeriesShift.map_X`
3. `RatFunc.PowerSeriesShift.formallySmoothForAdic`

The two noncomputable maps have explicit definition bodies; neither is a data
placeholder.
