# API Rationale: Definition 15.107.6

| Recalled API | Design reason |
|---|---|
| `branchNumber` | The branch number is an extended-natural cardinal of minimal primes after a chosen Henselization, allowing infinite branch sets. |
| `geometricBranchNumber` | The geometric invariant uses a strict Henselization to incorporate residue-field splitting. |

The chosen Henselization objects remain explicit parameters because they are not definitionally
canonical, while later invariance theorems show the resulting numbers are intrinsic.
