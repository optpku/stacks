# Definition 15.32.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Ideal.IsRegularIdeal` | Records local generation by regular sequences. |
| `Ideal.IsKoszulRegularIdeal` | Records local generation by finite Koszul-regular families. |
| `Ideal.IsH1RegularIdeal` | Records the degree-one homology variant independently. |
| `Ideal.IsQuasiRegularIdeal` | Records the associated-graded variant at the weakest level of the hierarchy. |

All four predicates live in the neutral `Ideal` namespace and share the same
principal-open locality pattern. The chapter creates no wrapper predicates.
