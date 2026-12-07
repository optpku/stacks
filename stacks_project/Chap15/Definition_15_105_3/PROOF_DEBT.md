# API Rationale: Definition 15.105.3

| Recalled API | Design reason |
|---|---|
| `HasWeakDimensionLE` | Weak dimension is a ring-level proposition parameterized by the explicit natural bound, suitable for instance-driven consequences. |
| `HasWeakDimensionLE.hasTorDimensionLE` | The module-level projection is the direct reusable consequence and avoids repeatedly unfolding the universal ring predicate. |

The bound remains an explicit index rather than a selected least weak dimension.  This supports
monotone reasoning and avoids noncomputable numeric data.
