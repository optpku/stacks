# API Rationale: Proposition 15.117.8

| Recalled API | Design reason |
|---|---|
| `IsSolutionFor.exists_of_essFiniteType` | Essential finite type supplies existence of a solution in the canonical branchwise sense. |
| `IsSolutionFor` | The target predicate is recalled explicitly so the proposition composes with the separable-upgrade API. |

The result is existential because the solution extension is not canonical.  Essential finite type
is an explicit mathematical hypothesis, not a locally synthesized replacement instance.
