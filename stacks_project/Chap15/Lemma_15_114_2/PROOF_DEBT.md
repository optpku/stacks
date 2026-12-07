# API Rationale: Lemma 15.114.2

| Recalled API | Design reason |
|---|---|
| `DVR.Completion.existsFiniteSeparableBaseChange` | A finite separable extension of the completed fraction field is presented as a base change from a finite separable extension before completion, matching the descent datum consumed downstream. |

The existential theorem belongs to the DVR completion API because its statement is independent of
this chapter's notation.  It returns only the mathematical descent witnesses required by the source
lemma and does not install noncanonical global instances.
