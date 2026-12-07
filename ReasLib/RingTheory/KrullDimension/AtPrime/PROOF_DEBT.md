# Proof debt: dimension-one AtPrime localizations

The leaf separates the ideal-height primitive from its localization corollary.
Both use the `DimensionLEOne` owner rather than introducing a second Krull
dimension predicate.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Ring.DimensionLEOne.height_eq_one_of_ne_bot` | Height-one statement at the ideal owner, reusable before choosing a localization.  The nonzero-prime side condition is explicit and avoids assuming a nontrivial ring globally. | `:= sorry` |
| `IsLocalization.AtPrime.ringKrullDim_eq_one_of_dimensionLEOne_of_ne_bot` | Localization view for prime-spectrum consumers; it names the canonical `Localization.AtPrime` carrier and derives dimension from the ideal theorem. | `:= sorry` |

The domain and dimension-at-most-one assumptions are retained exactly; no
noetherian or local-ring instance is added.

## Proof-unit manifest

1. `Ring.DimensionLEOne.height_eq_one_of_ne_bot` --
   `ReasLib/RingTheory/KrullDimension/AtPrime.lean`.
2. `IsLocalization.AtPrime.ringKrullDim_eq_one_of_dimensionLEOne_of_ne_bot` -- same file.
