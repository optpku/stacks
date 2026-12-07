# API Rationale: Lemma 15.78.5

| Recalled API | Design reason |
|---|---|
| `isPerfect_and_hasTorAmplitudeIn_of_isPseudoCoherent_of_restrictScalars_of_fiber_hasGlobalDimensionLE` | Fiberwise global-dimension theorem that returns both perfectness and the shifted target Tor-amplitude bound. |
| `HasGlobalDimensionLE` | Canonical predicate used for the uniform fiber hypothesis. |

Returning the conjunction keeps the numerical amplitude information available instead of discarding it
in a perfectness-only wrapper.
