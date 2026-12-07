# API Rationale: Lemma 15.97.6

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.BaseChange.comparison_isIso` | The generic base-change criterion attaches invertibility to the canonical eta comparison under its exact local hypotheses. |
| `CochainComplex.BerthelotOgus.Int.BaseChange.comparison_isIso_of_isPrincipal` | Principal target ideals supply the common specialization and remove generator bookkeeping. |
| `CochainComplex.BerthelotOgus.Int.BaseChange.termLinear_bijective_of_isPrincipal` | Termwise bijectivity is retained as the computational primitive behind the complex-level isomorphism. |

The term map and complex comparison stay distinct, allowing degreewise arguments without invoking
the full categorical result. Principality is a structural hypothesis of the selected ideal, while
comparison invertibility remains Prop evidence.
