# API Rationale: Lemma 15.113.8

| Recalled API | Design reason |
|---|---|
| `integralClosure.FixedPoints.isIntegralClosure` | The fixed-ring theorem identifies the integral closure in the subgroup fixed field, allowing ramification APIs to be reused after changing fields. |
| `integralClosure.FixedPoints.etaleAt_inertia` | Passing to the inertia fixed field is packaged as etaleness at the induced prime, the exact local property needed downstream. |

The fixed-ring identification supplies the algebraic model; the etaleness theorem supplies its local
ramification consequence.  Keeping them separate avoids building fixed-field-specific integral
closure data inside the chapter.
