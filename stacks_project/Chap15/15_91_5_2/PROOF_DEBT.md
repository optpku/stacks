# API Rationale: 15.91.5.2

| Recalled API | Design reason |
|---|---|
| `beauvilleLaszloCech_comp_eq_zero` | The zero-composite law is generic in the base-change map; specializing the existing theorem to `algebraMap R (principalAdicCompletion f)` avoids a redundant completion-only theorem. |

The completion map is canonical and therefore supplied directly at the call site. The source keeps
the specialization as a checked view, not as a new declaration, so there is one owner for the map
equation and no proof unit to maintain.
