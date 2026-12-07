# Lemma 15.43.6 API rationale

This file recalls the three reduced-completion statements and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAnalyticallyUnramified.isReduced_of_completion` | Isolates the always-valid descent direction from reduced completion to reduced source. |
| `IsAnalyticallyUnramified.exists_reduced_with_nonreduced_completion` | Keeps the failure of the unrestricted converse as an existential counterexample, selecting no concrete ring at statement stage. |
| `NagataRing.isReduced_iff_completion_isReduced` | States the exact additional Nagata hypothesis under which reducedness becomes a biconditional. |

Three atomic theorems let callers use the valid direction, counterexample, or corrected converse
independently rather than unpacking a conjunction.
