# API Rationale: Lemma 15.98.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.DerivedTower.Perfect.limit` | The generic theorem isolates the exact inverse-system hypotheses under which a Cartesian tower of perfect stages has perfect homotopy limit. |
| `CategoryTheory.ModuleCat.DerivedTower.Perfect.Limit.baseChangeMap_isIso` | The explicit base-change comparison for a presented limit recovers each stage and retains its canonical orientation. |

Perfectness and stage recovery are separated so callers can use either conclusion. Surjectivity,
local nilpotence, and Cartesianity remain explicit tower evidence rather than ambient instances.
