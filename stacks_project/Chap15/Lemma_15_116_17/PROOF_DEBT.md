# API Rationale: Lemma 15.116.17

| Recalled API | Design reason |
|---|---|
| `IsWeakSolutionFor.exists_of_complete` | Completeness of the source DVR gives existence of a weak solution, the final local input before Epp's theorem. |
| `IsExtensionOfDiscreteValuationRings.of_tower` | The tower constructor packages compatible DVR extensions using their canonical algebra structures. |
| `IsWeakSolutionFor` | The theorem returns the shared global predicate so it composes directly with earlier elimination and descent results. |

Tower formation is reusable structural data; solution existence remains proposition-valued.  No
completed extension or solution field is promoted to a global canonical choice.
