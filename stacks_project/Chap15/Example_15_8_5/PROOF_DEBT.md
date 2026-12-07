# Example 15.8.5 API

This source leaf recalls the three finite-free computations from
`ReasLib.RingTheory.FittingIdeal.Free`.

| Recalled API | Source role |
|---|---|
| `FittingIdeal.free_eq_bot_or_top` | Gives the complete `k < n` / `n <= k` computation of the intrinsic ideal. |
| `FittingIdeal.free_eq_bot_of_lt` | Provides the source's vanishing branch in its natural hypothesis form. |
| `FittingIdeal.free_eq_top_of_le` | Provides the unit-ideal branch without downstream conditional simplification. |

The former global chapter names had no external consumer and duplicated a ring-generic theorem,
so the namespace-qualified owner is now the only declaration family.  The source retains all three
07ZB checks for traceability.

No local instance or notation is introduced.  This file declares no theorem and constructs no
data, so it has no local proof-unit or concrete-data manifest.  Detailed proof routes and API
reasons live in `FittingIdeal/Free/PROOF_DEBT.md`.
