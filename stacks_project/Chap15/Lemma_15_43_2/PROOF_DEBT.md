# Lemma 15.43.2 API rationale

This file recalls depth invariance under maximal-ideal completion and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AdicCompletion.moduleDepth_eq` | Uses the existing module-depth invariant on the two self-modules, avoiding a duplicate ring-only depth definition. |

The equality is symmetric and immediately composable with flat-fiber Cohen-Macaulay APIs.
