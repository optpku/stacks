# API Rationale: Lemma 15.115.4

| Recalled API | Design reason |
|---|---|
| `DVR.Field.BaseChange.formallySmoothAtOfTameAndDvd` | Abhyankar's lemma is exposed in its reusable branchwise form: tame source ramification and index divisibility imply formal smoothness after base change. |

The owner theorem takes arithmetic conditions as explicit propositions and concludes the canonical
branch property.  This avoids hiding divisibility in typeclass search and keeps the general
formal-smoothness interface usable outside Abhyankar's lemma.
