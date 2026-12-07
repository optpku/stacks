# Dimension-at-most-one proof debt

This leaf owns the domain specialization converting numerical ring Krull
dimension one into the structural `Ring.DimensionLEOne` predicate.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `Ring.dimensionLEOne_of_ringKrullDim_eq_one` | 5/5 | Downstream local-ring and Dedekind arguments consume the structural predicate, while source statements often provide the numeric equality.  This atomic bridge avoids repeating that conversion and does not redefine either notion. |

The assumptions are exactly a commutative domain and the equality
`ringKrullDim R = 1`; locality and Noetherianity are not needed for this
implication and are intentionally absent.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/KrullDimension/DimensionLEOne.lean` | `Ring.dimensionLEOne_of_ringKrullDim_eq_one` | `:= sorry` | pending |
