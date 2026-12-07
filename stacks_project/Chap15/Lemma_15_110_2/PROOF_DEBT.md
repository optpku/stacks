# API Rationale: Lemma 15.110.2

| Recalled API | Design reason |
|---|---|
| `typed specialization of IsFormallyCatenaryRing.not_universally` | The source check states the contrapositive implication for a local ring without adding a Noetherian instance explicitly. |
| `IsFormallyCatenaryRing.not_universally` | The owner theorem connects failure of the formal class directly to failure of universal catenarity. |

The theorem is proposition-level and uses canonical ring classes.  The typed specialization only
documents source shape and does not create a local-ring-specific alias.
