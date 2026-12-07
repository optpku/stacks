# Lemma 15.43.9 API rationale

This file recalls bijectivity of the flat local completion map and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AdicCompletion.mapLocal_bijective_of_flat` | Keeps maximal-ideal equality and residue-field bijectivity explicit, then concludes bijectivity of the existing canonical map without selecting inverse `RingEquiv` data. |

The statement-stage theorem remains Prop-valued, so its deferred proof cannot contaminate map data.
