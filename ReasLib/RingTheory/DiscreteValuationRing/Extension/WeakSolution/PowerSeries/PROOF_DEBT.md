# Proof debt: power-series weak solutions

This leaf owns the two source-faithful implications in Example 15.116.2 for the canonical
uniformizer-root extension of `k[[X]]`.

## Proof-unit manifest

| Declaration | Canonical route | Status |
| --- | --- | --- |
| `DVR.UniformizerRoot.PowerSeries.not_isSeparable_of_isWeakSolutionFor` | Under a separability hypothesis, construct the bad normalization branch supplied by the uniformizer-root API and contradict the maximal-ideal characterization of weakly unramified branches. | `:= sorry` proposition |
| `DVR.UniformizerRoot.PowerSeries.isSolutionFor_of_not_isSeparable` | Use the one-`p`th-root tensor-product reducedness criterion to obtain a `p`th root of the uniformizer in `K₁`; collapse each normalized branch to the identity and transport formal smoothness. | `:= sorry` proposition |

Both deferred declarations are in
`ReasLib/RingTheory/DiscreteValuationRing/Extension/WeakSolution/PowerSeries.lean`, and each has
one immediately following `Proof strategy:` comment. The local `Fact (Irreducible π)` and
`NeZero p` bindings in their statements pin the canonical power-series model; they do not choose
new mathematical data.

## Data audit

This leaf introduces no carrier, map, algebra structure, root, normalization branch, or chosen
witness. It specializes the explicit owners from `UniformizerRoot` and `WeakSolution` and leaves
only the two proposition-valued implications deferred.
