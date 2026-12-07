# API Rationale: Lemma 15.87.11

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.Stage.TowerFunctor.essSurj_of_resolution` | Essential-surjectivity theorem consuming an explicit functorial resolution mechanism. |
| `CategoryTheory.DerivedLimit.Stage.TowerFunctor.essSurj_of_enoughInjectives` | Canonical enough-injectives specialization used for abelian groups. |

The generic resolution owner keeps construction hypotheses explicit; the enough-injectives theorem
is an ergonomic specialization rather than a second stage-tower functor.
