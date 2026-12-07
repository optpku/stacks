# API Rationale: Situation 15.6.1

| Recalled API | Design reason |
|---|---|
| `SurjectiveRingPullbackSituation` | The four-ring square, maps, surjectivity, and pullback law are bundled coherently as reusable situation data. |
| `SurjectiveRingPullbackSituation.Bprime` | The pullback ring is a named projection of the situation rather than a repeated subtype expression. |
| `SurjectiveRingPullbackSituation.bprimeToB` | The first canonical projection map is explicit data. |
| `SurjectiveRingPullbackSituation.bprimeToAprime` | The second canonical projection map is named separately to avoid algebra-map ambiguity. |
| `SurjectiveRingPullbackSituation.comm` | The square's commutativity is exposed as its principal compatibility law. |
| `SurjectiveRingPullbackSituation.isPullback` | The universal pullback property is packaged for categorical descent APIs. |

The situation bundle prevents incompatible local algebra structures.  Maps and laws remain separate
projections so callers use only the required part.
