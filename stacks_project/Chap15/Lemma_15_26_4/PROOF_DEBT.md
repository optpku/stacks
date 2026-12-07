# Lemma 15.26.4 API rationale

This file recalls the finite-locally-free strict-transform theorem and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AffineBlowupChart.StrictTransform.finiteLocallyFreeOfRank` | Returns the standard rank property on each Fitting chart, while prime-local rank trivializations remain explicit propositions rather than search instances. |

The owner adds no Noetherian or domain hypothesis absent from the statement and selects no local
basis.
