# Lemma 15.45.5 API rationale

This file recalls nilradical extension through Henselizations and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsHenselizationOf.map_nilradical` | Gives the ideal equality for the ordinary Henselization structural map, the primitive form used by quotient and reducedness arguments. |
| `IsStrictHenselizationOf.map_nilradical` | Keeps the strict-Henselization equality separate because its structural map and typeclass owner are distinct. |

Ideal equality is more reusable than a prepackaged reducedness consequence and selects no radical
generator or quotient equivalence.
