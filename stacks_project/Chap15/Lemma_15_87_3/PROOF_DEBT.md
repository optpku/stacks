# API Rationale: Lemma 15.87.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.SequentialInverseSystem.LimitHomology.isIso_of_r1Vanishing` | Degree-polymorphic comparison theorem specialized by the facade to degree zero. |
| `CategoryTheory.SequentialInverseSystem.LimitHomology.shortExact_of_r1Vanishing` | Fine-grained short exact sequence underlying the comparison isomorphism. |
| `CategoryTheory.SequentialInverseSystem.LimitHomology.isIso_of_mittagLeffler` | Ergonomic specialization replacing explicit `R1` hypotheses by Mittag-Leffler evidence. |

The owner is degree-generic; the source specialization therefore needs no chapter alias.  The
short exact result remains available when full invertibility is not required.
