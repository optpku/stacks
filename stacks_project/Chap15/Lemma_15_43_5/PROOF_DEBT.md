# Lemma 15.43.5 API rationale

This file recalls the DVR criterion for maximal-ideal completion and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AdicCompletion.isDiscreteValuationRing_iff` | Packages domain structures existentially on both sides because domainhood is part of the DVR property being compared, not a one-sided ambient assumption. |

The owner gives a symmetric criterion without choosing valuation or uniformizer data.
