# Lemma 15.45.8 API rationale

This file recalls depth preservation for Henselizations and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsHenselizationOf.moduleDepth_eq` | States self-module depth equality directly for an ordinary Henselization, reusing the canonical module-depth invariant. |
| `IsStrictHenselizationOf.moduleDepth_eq` | Gives the strict-Henselization counterpart under its distinct structure class. |

Base Noetherianity is retained where mathematically needed; target Noetherianity is inferred from
the owner rather than required as a redundant parameter.
