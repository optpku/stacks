# Lemma 15.43.3 API rationale

This file recalls Cohen-Macaulay equivalence with maximal-ideal completion and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AdicCompletion.cohenMacaulay_iff` | Provides both preservation and reflection in one rewrite theorem on canonical self-module predicates. |

No one-way wrapper or separate completion module structure is needed.
