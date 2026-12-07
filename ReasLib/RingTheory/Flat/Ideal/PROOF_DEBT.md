# Flat-ideal filtered-colimit proof debt

This leaf records the passage from flatness of finitely generated ideals to
flatness of an arbitrary ideal.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `Ideal.flat_of_fg_flat` | 5/5 | Ideals are filtered colimits of their finitely generated subideals.  The explicit function `hfg` keeps the finite-stage premise ordinary and composable, while `I` remains the arbitrary ideal being concluded flat. |

Only `[CommRing R]` is needed for the ideal-as-module and filtered-colimit
construction.  No weak-dimension, valuation, or Noetherian assumption is
introduced.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Flat/Ideal.lean` | `Ideal.flat_of_fg_flat` | `:= sorry` | pending |
