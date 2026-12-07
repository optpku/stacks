# API Rationale: Lemma 15.115.3

| Recalled API | Design reason |
|---|---|
| `DVR.Field.BaseChange.formallySmoothAt` | Formal smoothness is attached to a selected normalization branch, the local object on which the property is mathematically meaningful. |

The canonical map between integral closures remains an implementation dependency of the ReasLib
owner rather than a second source entry.  This keeps the chapter facade focused on the branchwise
property and avoids a chapter-specific normalization map.
