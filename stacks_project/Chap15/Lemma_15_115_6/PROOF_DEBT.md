# API Rationale: Lemma 15.115.6

| Recalled API | Design reason |
|---|---|
| `DVR.Field.IsTamelyRamified.ofTower` | Tameness descends along a finite separable tower, stated directly on the canonical field-extension predicate so no integral-closure branch data leaks into callers. |

The tower theorem is a property-level implication, not a construction of intermediate fields or
valuations, and therefore carries no additional witness API.
