# Lemma 15.43.1 API rationale

This file recalls Krull-dimension invariance under maximal-ideal completion and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AdicCompletion.ringKrullDim_eq` | States equality on the canonical completion of a Noetherian local ring, with no unnecessary domain or catenary assumptions. |

The completion model is fixed by the owner; no spectrum equivalence or prime correspondence is
selected in the facade.
