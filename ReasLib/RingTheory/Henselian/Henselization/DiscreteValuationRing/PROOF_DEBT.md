# DVR property under henselization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.isDiscreteValuationRing_tfae` | Packages the three DVR comparisons while making the required domain structure existential on every branch. |

The existential `IsDomain` witnesses are intentional: DVR transport is a
property comparison and must not install any branch's domain proof as a
global instance. The theorem reuses regularity and Krull-dimension invariance
instead of exposing their proof infrastructure.

## Exact proof-unit manifest

`IsHenselizationOf.isDiscreteValuationRing_tfae` in
`ReasLib/RingTheory/Henselian/Henselization/DiscreteValuationRing.lean` has
body exactly `:= sorry`.
