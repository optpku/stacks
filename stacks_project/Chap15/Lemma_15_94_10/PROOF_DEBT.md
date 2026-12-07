# API Rationale: Lemma 15.94.10

| Recalled API | Design reason |
|---|---|
| `ModuleCat.IsDerivedCompleteWithRespectTo.henselianRing` | Derived completeness of the regular module is the reusable hypothesis that canonically equips the pair with a Henselian-ring structure. |

The result is provided as the standard `HenselianRing` instance because the structure is canonical
once the ideal and completeness evidence are fixed. The facade does not introduce a chapter-local
lifting predicate or choose roots explicitly.
