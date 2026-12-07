# API Rationale: Lemma 15.116.12

| Recalled API | Design reason |
|---|---|
| `IsWeakSolutionFor.exists_of_degree_p_galois` | A degree-p Galois extension admits a weak solution, stated directly on the canonical global solution predicate. |
| `IsWeakSolutionFor.exists_of_degree_p_galois_of_intersection` | The power-intersection hypothesis is exposed as the precise additional input for the refined construction. |
| `IsWeakSolutionFor.exists_of_degree_p_galois_of_extension` | The DVR-extension companion avoids forcing callers with ring-level data to rebuild the field-model hypotheses. |
| `PerfectClosure.powerIntersection` | The perfect-closure power intersection is named canonical subfield data used uniformly across finite-level arguments. |
| `PerfectClosure.powerIntersection_eq` | The equality theorem supplies the concrete description needed to discharge intersection hypotheses. |
| `DVR.Field.IsTotallyRamified` | Total ramification is the independent field-extension condition controlling the degree-p branch. |
| `IsWeakSolutionFor` | The target remains the shared weak-solution predicate, not a degree-p-specific replacement. |

The owner offers field, intersection-refined, and DVR-extension entry points because consumers hold
different presentations of the same problem.  The power intersection is canonical data; the weak
solution itself remains existential and is never installed globally.
