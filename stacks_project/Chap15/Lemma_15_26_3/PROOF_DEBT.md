# Lemma 15.26.3 API rationale

This file recalls the strict-transform Fitting-ideal calculation and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AffineBlowupChart.StrictTransform.fittingIdeal_eq_top` | Lives with the strict-transform owner because it is the fundamental chartwise calculation; rank index and chart parameter remain explicit selected data. |

Module finiteness stays the canonical assumption needed to form Fitting ideals. No chart or
generator is chosen by the theorem.
