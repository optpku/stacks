# Reduced local rings and completion: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsAnalyticallyUnramified.isReduced_of_completion` | Isolates the always-valid descent direction from a reduced completion. |
| `IsAnalyticallyUnramified.exists_reduced_with_nonreduced_completion` | Records the obstruction to a general converse as a Prop-valued counterexample. |
| `NagataRing.isReduced_iff_completion_isReduced` | Restores the converse under the canonical Nagata hypothesis and packages the two directions as an iff. |

The first theorem does not require the source to be reduced. The counterexample
is an existential proposition, so statement-stage `sorry` does not create a
chosen ring. In the Nagata criterion, Noetherianity is inherited from
`NagataRing`; adding a separate instance would be redundant.

## Exact proof-unit manifest

The following three declarations in
`ReasLib/RingTheory/AdicCompletion/AnalyticallyUnramified/ReducedCompletion.lean`
have bodies exactly `:= sorry`:

1. `IsAnalyticallyUnramified.isReduced_of_completion`
2. `IsAnalyticallyUnramified.exists_reduced_with_nonreduced_completion`
3. `NagataRing.isReduced_iff_completion_isReduced`
