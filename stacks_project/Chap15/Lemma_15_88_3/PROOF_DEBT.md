# API Rationale: Lemma 15.88.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.Stage.tower` | Explicit stagewise tower of a derived sequential system. |
| `CategoryTheory.DerivedLimit.Stage.towerFunctor` | Functorial packaging of stage evaluation. |
| `CategoryTheory.DerivedLimit.isDerivedLimit_of_tower` | Nonempty derived-limit presentation for the total derived inverse-limit object. |

The tower is concrete data, while its derived-limit presentation remains noncanonical existence;
the facade therefore recalls `Nonempty` rather than choosing a witness.
