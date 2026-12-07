# API Rationale: Lemma 15.92.7

| Recalled API | Design reason |
|---|---|
| `ModuleCat.DerivedComplete.quotient_isZero` | This is the derived-complete Nakayama lemma in its categorical zero-object form, which composes directly with `ModuleCat` exactness and avoids choosing element representatives. |

Finite generation stays attached to the ideal, and derived completeness to the module/ideal pair.
No Noetherian hypothesis is added: the finitely generated quotient criterion is the sharp reusable
assumption surface.
