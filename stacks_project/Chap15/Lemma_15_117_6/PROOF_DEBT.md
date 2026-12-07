# API Rationale: Lemma 15.117.6

| Recalled API | Design reason |
|---|---|
| `IsSolutionFor.exists_separable_of_exists` | Existence of an arbitrary solution can be upgraded to existence of a separable solution, packaging the reduction steps behind one theorem. |
| `IsSolutionFor` | The premise is the canonical ordinary solution predicate used throughout the chapter. |
| `IsSeparableSolutionFor` | The conclusion records the stronger generic separability requirement explicitly. |

The theorem relates two property interfaces and leaves the upgraded extension existential.  It does
not install a preferred separable solution or duplicate either predicate.
