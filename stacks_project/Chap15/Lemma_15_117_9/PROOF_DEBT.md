# API Rationale: Lemma 15.117.9

| Recalled API | Design reason |
|---|---|
| `IsSolutionFor.exists_separable_of_essFiniteType` | Essential finite type yields a separable solution, combining existence and separable upgrade in the source-oriented direction. |
| `IsSolutionFor.exists_separable_of_essFiniteType_of_target` | The target-oriented companion accepts essential finite type on the opposite normalization map, matching the data available in base-change applications. |
| `IsSeparableSolutionFor` | Both theorems return the shared strengthened solution predicate rather than distinct directional notions. |

The two entry points differ only in where essential finite type is known; retaining both avoids
nontrivial transport at every call site.  Their witnesses remain existential and no branch is
chosen globally.
