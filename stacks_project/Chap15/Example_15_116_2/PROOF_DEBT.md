# API Rationale: Example 15.116.2

| Recalled API | Design reason |
|---|---|
| `DVR.UniformizerRoot.PowerSeries.not_isSeparable_of_isWeakSolutionFor` | In the power-series counterexample, any weak solution forces failure of separability; the implication is stated directly on the canonical solution predicate. |
| `DVR.UniformizerRoot.PowerSeries.isSolutionFor_of_not_isSeparable` | Conversely, the nonseparable extension satisfies the relevant solution property, completing the example without a duplicate chapter construction. |

The two directions are separate because one is an obstruction and the other constructs the desired
property.  Both reuse the uniformizer-root power-series model and introduce no local field carrier.
