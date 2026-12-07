# Lemma 15.45.7 API rationale

This file recalls Krull-dimension invariance for Henselizations and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsHenselizationOf.ringKrullDim_eq` | States dimension equality for the ordinary structure class in the orientation used by downstream arithmetic. |
| `IsStrictHenselizationOf.ringKrullDim_eq` | Provides the parallel strict-Henselization theorem without conflating its residue-field extension data. |

Neither theorem adds Noetherian or domain assumptions, and neither selects a prime-chain
correspondence.
