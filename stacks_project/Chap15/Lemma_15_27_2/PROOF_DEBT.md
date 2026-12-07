# Lemma 15.27.2 API rationale

This file is a tagged recall of flatness of the completed direct sum and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AdicCompletion.directSum_flat` | Allows an arbitrary index type in an independent universe and states flatness directly, without exposing a basis enumeration or completed-module presentation. |

Only Noetherianity of the base ring is required. The result is a canonical property of the named
completion, so no additional map data is introduced.
