# Lemma 15.42.4 API rationale

This file recalls Cohen-Macaulay ascent along a regular map and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.Regular.cohenMacaulayRing` | Places the ascent theorem under map regularity, requiring only the canonical Cohen-Macaulay source property and Noetherian target. |

The theorem introduces no local depth witnesses, prime choices, or redundant source finiteness
assumptions.
