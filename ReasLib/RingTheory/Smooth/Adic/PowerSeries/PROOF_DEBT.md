# Adic formal smoothness of power series: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `rational_to_mvPowerSeries_formally_smooth_for_madic` | Exposes the characteristic-zero coefficient map from the canonical prime field. |
| `zmod_to_mvPowerSeries_formally_smooth_for_madic` | Exposes the characteristic-`p` coefficient map from the canonical `ZMod p` prime field. |
| `int_to_mvPowerSeries_over_cohenRing_formally_smooth_for_madic` | Gives the mixed-characteristic coefficient map from `Int` for a Cohen ring. |

All three theorems allow an arbitrary finite variable type rather than forcing
an enumeration by `Fin n`. The target ideal is the canonical maximal ideal of
the power-series ring, so callers do not pass a duplicate ideal.

The positive-characteristic section installs `ZMod.algebra L p` only locally.
This pins the canonical prime-field algebra and prevents an instance diamond;
the algebra structure does not appear as an extra public parameter.

## Exact proof-unit manifest

The following three declarations in
`ReasLib/RingTheory/Smooth/Adic/PowerSeries.lean` have bodies exactly
`:= sorry`:

1. `rational_to_mvPowerSeries_formally_smooth_for_madic`
2. `zmod_to_mvPowerSeries_formally_smooth_for_madic`
3. `int_to_mvPowerSeries_over_cohenRing_formally_smooth_for_madic`
