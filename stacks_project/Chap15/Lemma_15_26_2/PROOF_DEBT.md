# Lemma 15.26.2 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `AffineBlowupChart.BaseChange.instAlgebraSourceChartTarget` | Turns the canonical chart comparison into the source-to-target algebra structure expected by flatness and finite-presentation APIs. |
| `AffineBlowupChart.BaseChange.instModuleSourceChartStrictTransform` | Restricts the target-chart module action to the source chart without introducing a chapter-local instance. |
| `AffineBlowupChart.Valuation.existsFlatFinitelyPresentedStrictTransforms` | Keeps the chosen center and nonzero parameter existential while returning all algebra and module flattening properties in one source-faithful proposition. |

The valuation subring and domination relation are explicit because they define
the approximation target.  Domain, local-ring, fraction-field, finite-type,
and module-finiteness assumptions are canonical ambient structures.
