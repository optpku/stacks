# Lemma 15.22.10 API rationale

This file specializes the flatness criterion to valuation rings and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.Flat.iff_isTorsionFree_of_isBezout` | Owns the result at the more reusable Bezout-domain boundary; a valuation ring is only one canonical source of that property. |

The module need not be finite, and no selected valuation or local-ring data appears in the
interface.
