# API Rationale: Lemma 15.109.7

| Recalled API | Design reason |
|---|---|
| `typed specialization of BranchNumber.eq_completion_of_ringKrullDim_eq_one` | The source check fixes the ordinary branch-count equality for chosen Henselizations of a one-dimensional local ring and its completion. |
| `typed specialization of GeometricBranchNumber.eq_completion_of_ringKrullDim_eq_one` | The strict-Henselization companion records geometric branch-count equality. |
| `BranchNumber.eq_completion_of_ringKrullDim_eq_one` | The reusable owner theorem states ordinary invariance from the exact Krull-dimension equality. |
| `GeometricBranchNumber.eq_completion_of_ringKrullDim_eq_one` | The geometric owner remains atomic because it uses different Henselization data. |

The dimension-one equation is explicit proof evidence rather than an inferred class.  Chosen
Henselizations remain parameters, while the equality shows that the resulting extended-natural
invariants agree.
