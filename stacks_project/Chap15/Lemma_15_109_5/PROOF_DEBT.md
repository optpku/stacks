# API Rationale: Lemma 15.109.5

| Recalled API | Design reason |
|---|---|
| `IsHenselizationOf.Completion.Comparison.exists_minimalPrime_of_completion_quotient_dimension_one` | The theorem existentially lifts a completion branch in the one-dimensional quotient case to a Henselization branch. |

The preimage prime is noncanonical and therefore returned existentially.  Dimension and completion
comparison hypotheses remain explicit, while ideal/primality facts use canonical predicates.
