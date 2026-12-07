# API Rationale: Lemma 15.117.5

| Recalled API | Design reason |
|---|---|
| `IsSolutionFor.exists_separable_of_purelyInseparable_prime` | From a solution over a prime purely inseparable extension, the theorem produces a separable solution without selecting a canonical separable field. |
| `IsSolutionFor` | The input remains the standard branchwise solution property. |
| `IsSeparableSolutionFor` | The output uses the distinct strengthened predicate, making the added separability explicit in the type. |

Ordinary and separable solutions are deliberately separate predicates.  The upgrade is existential
because its separable replacement is noncanonical.
