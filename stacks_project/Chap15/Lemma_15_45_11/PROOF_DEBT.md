# Lemma 15.45.11 API rationale

This file recalls the DVR comparison among a local ring, its Henselization, and its strict
Henselization; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsHenselizationOf.isDiscreteValuationRing_tfae` | Keeps all three DVR clauses in one source-facing TFAE and packages each branch's domain witness existentially rather than installing it as ambient instance data. |

The owner reuses regularity and dimension transport and selects no valuation, uniformizer, or
domain proof globally.
