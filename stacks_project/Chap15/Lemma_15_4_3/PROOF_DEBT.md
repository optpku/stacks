# API Rationale: Lemma 15.4.3

| Recalled API | Design reason |
|---|---|
| `LinearMap.IsArtinReesBound.baseChange_of_finite` | A finite base change transports an Artin--Rees bound under the source's finiteness hypotheses. |
| `LinearMap.IsArtinReesBound.baseChange` | The general base-change theorem exposes the structural condition independently of the finite convenience wrapper. |

General and finite entry points serve different available hypotheses while preserving one canonical
Artin--Rees predicate.
