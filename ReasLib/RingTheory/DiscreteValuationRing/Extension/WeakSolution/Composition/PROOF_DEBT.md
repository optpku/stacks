# Proof debt: composition of weak and formal-smooth solutions

This leaf owns the four 09ES ascent/descent statements for solutions in a tower of extensions of
discrete valuation rings.

## Proof-unit manifest

| Declaration | Canonical route | Status |
| --- | --- | --- |
| `weakSolutionFor_of_weakSolutionFor_comp` | Lift an intermediate normalization branch by lying over and descend ramification index one along the localized DVR tower. | `:= sorry` proposition |
| `solutionFor_of_solutionFor_comp` | Use the same lifted branch chain and descend weak ramification plus residue-field separability from the composite formal-smooth branch. | `:= sorry` proposition |
| `weakSolutionFor_comp_of_weakSolutionFor_of_reducedTensorProductFactors` | Contract a top branch to its intermediate reduced-tensor factor, transport the factor hypothesis, and compose weakly unramified localized maps. | `:= sorry` proposition |
| `solutionFor_comp_of_solutionFor_of_reducedTensorProductFactors` | Transport the factorwise formal-smooth hypothesis to the middle branch and compose it with the first solution branch. | `:= sorry` proposition |

All four deferred declarations are in
`ReasLib/RingTheory/DiscreteValuationRing/Extension/WeakSolution/Composition.lean`, and each has one
immediately following `Proof strategy:` comment. The proof-filling stage must preserve the actual
branch chain `p ⊂ q ⊂ r`; it must not select a global ordering of the reduced tensor-product
factors.

## Data audit

This leaf introduces no carriers, maps, factor decompositions, branches, or chosen witnesses. The
factor hypotheses use the canonical `MaximalSpectrum` index and the explicit
`DVR.BaseChange.IsWeakSolutionOnFactor` / `IsSolutionOnFactor` predicates. All current debt is
proposition-valued.
