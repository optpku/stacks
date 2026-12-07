# API Rationale: Lemma 15.5.2

| Recalled API | Design reason |
|---|---|
| `IsPullback.finiteType_pi_of_surjective_of_finiteType` | In a pullback square, the product comparison is finite type under surjectivity and finite-type legs. |
| `IsPullback.finiteType_pi_of_surjective` | The convenience theorem infers the remaining finiteness data from the ambient pullback hypotheses. |

The explicit and inferred variants avoid overloading callers with redundant hypotheses while keeping
surjectivity visible.
