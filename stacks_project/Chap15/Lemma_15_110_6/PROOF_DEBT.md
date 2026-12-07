# API Rationale: Lemma 15.110.6

| Recalled API | Design reason |
|---|---|
| `typed specialization of UniversallyCatenaryRing.of_henselization` | Geometrically normal formal fibers yield universal catenarity of any chosen Henselization. |
| `typed specialization of UniversallyCatenaryRing.of_unibranch` | In the unibranch case the same formal-fiber hypothesis yields universal catenarity of the base ring. |
| `IsFormallyCatenaryRing.of_henselization` | The first atomic step establishes formal catenarity through a chosen Henselization. |
| `IsFormallyCatenaryRing.of_unibranch` | The unibranch atomic step proves formal catenarity directly on the base. |
| `UniversallyCatenaryRing.of_henselization` | This convenience theorem composes formal catenarity with the formal-to-universal transfer. |
| `UniversallyCatenaryRing.of_unibranch` | The base-ring companion packages the same composition in the unibranch setting. |

Formal and universal conclusions are both exposed because the former is reusable independently of
Ratliff's transfer.  Formal-fiber normality is explicit evidence, while Henselization and unibranch
structures are canonical ambient properties of the chosen rings.
