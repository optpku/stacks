# Proof Debt: Valuation-Domination Existence

The existence owners expose only proposition-valued witnesses and domination inequalities.
No valuation, localization map, or normalization carrier is selected by a deferred proof.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Valuation/Domination/FiniteExtension` | `ValuationSubring.exists_dvr_dominating_of_not_isField_of_finiteDimensional` | Apply the one-dimensional local-overring owner, install finite-dimensionality for its integral closure, choose a prime over the maximal ideal, and use the nonzero-prime DVR owner followed by `ValuationSubring.exists_ofDvr_dominating`. |
| `Valuation/Domination/EssentialFiniteType` | `ValuationSubring.exists_dvr_dominating_of_not_isField_of_essFiniteType` | Choose a finite transcendence basis, use the multivariate fraction-field base-change equivalence and closed-point localization to reduce to the finite-dimensional owner, then compose the local domination inequality. |
