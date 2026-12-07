# API Rationale: Example 15.91.12

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.BeauvilleLaszlo.quotientPrimaryComponentWitness` | The explicit quotient class is reusable concrete data: it identifies the obstruction without hard-coding the analytic smooth-germ presentation into the formal API. |
| `LocalizedModule.Away.BeauvilleLaszlo.quotientPrimaryComponentWitness_ne_zero` | Nonvanishing is separated from witness construction so the data remains auditable and downstream proofs can invoke only the required property. |
| `LocalizedModule.Away.BeauvilleLaszlo.quotient_notGlueableAlong_principalAdicCompletion_of_witness` | The generic theorem converts any witness satisfying the algebraic hypotheses into failure of glueability, making the source example a specialization rather than an owner. |

The witness is an explicit definition, not a choice hidden behind an existential theorem. The
nonzero and nonglueability statements are Prop-valued layers, which preserves the concrete-data
boundary and allows other examples to reuse the same obstruction theorem.
