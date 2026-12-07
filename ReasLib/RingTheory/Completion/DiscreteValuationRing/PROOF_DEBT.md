# Discrete valuation rings and completion: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `AdicCompletion.isDiscreteValuationRing_iff` | Combines completion invariance of regular-locality and dimension into the standard DVR characterization. |

Each side existentially packages its `IsDomain` instance because domainhood is
part of the property being compared; requiring `[IsDomain A]` outside the iff
would make the reverse direction weaker and source-unfaithful. The existential
is Prop-valued and does not select domain data.

## Exact proof-unit manifest

The declaration `AdicCompletion.isDiscreteValuationRing_iff` in
`ReasLib/RingTheory/Completion/DiscreteValuationRing.lean` has body exactly
`:= sorry`.
