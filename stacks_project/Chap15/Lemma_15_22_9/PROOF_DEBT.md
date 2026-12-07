# Lemma 15.22.9 API rationale

This file recalls Mathlib's flat-implies-torsion-free instance and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `inferInstance : Module.IsTorsionFree R M` | Checks the ergonomic source conclusion through canonical inference from a flat module over a domain. |
| `Module.Flat.isTorsionFree` | Records the named instance owner so downstream files can import Mathlib directly rather than depend on a chapter wrapper. |

The two checks are an inferred view and its owner, not duplicate theorems. No module finiteness or
locality assumption is introduced.
