# 15.11.6.1 API rationale

This facade has no independent proof unit and keeps its ideal and section explicit.

| Recalled API | Design reason |
|---|---|
| `Algebra.Etale.exists_quotientProductEquiv_of_section` | The etale namespace records the hypothesis driving the split, while proposition-valued existence avoids selecting quotient-product equivalence data from statement-stage proof debt. |
