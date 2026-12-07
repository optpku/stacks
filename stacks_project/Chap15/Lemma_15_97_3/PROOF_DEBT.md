# API Rationale: Lemma 15.97.3

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.etaDeterminantalIdeal_baseChange_of_bounded` | The bounded theorem states the literal determinantal-ideal transport under scalar extension where the complex model is explicit. |
| `CochainComplex.BerthelotOgus.Int.etaDeterminantalIdeal_baseChange` | The general theorem packages the derived/model transport and is the stable downstream API. |

The two layers separate matrix-level bounded computation from derived-category use. The scalar map
and eta regularity evidence remain explicit; no base-change instance beyond the canonical algebra
structure is introduced.
