# API Rationale: Lemma 15.125.6

| Recalled API | Design reason |
|---|---|
| `isBezout_of_isElementaryDivisorDomain` | Diagonal reduction implies the Bezout ideal property, exposing the weaker structure independently. |
| `IsElementaryDivisorDomain.hasElementaryDivisorDiagonal` | The class supplies existence of an elementary-divisor diagonal for each matrix without fixing one globally. |

The class-to-structure theorem and per-matrix existence theorem are separate.  Nonunique row and
column transformations stay local witnesses.
