# Lemma 15.25.4 API rationale

This entry recalls the two graded owner theorems and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Algebra.FinitePresentation.ofGradedFlat` | Algebra clause; this is the clause that requires `[Module.Flat R S]`. |
| `Module.FinitePresentation.ofGradedFlat` | Module clause; it requires only `R`-flatness of `M` and does not inherit irrelevant algebra flatness. |

Both statements share the explicit grading and
`PrimeLocalization.DetectsEquality R` inputs, but remain separate so their
assumption boundaries stay visible.
