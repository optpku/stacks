# API Rationale: Lemma 15.98.4

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.IdealPowerTower.Perfect.limit` | The ideal-power specialization derives perfectness from a perfect first stage and Cartesian transition comparisons. |
| `CategoryTheory.ModuleCat.IdealPowerTower.limit_isDerivedComplete` | Derived completeness is supplied by the shared ideal-power tower theorem; the facade specializes it without defining a duplicate. |
| `CategoryTheory.ModuleCat.IdealPowerTower.Perfect.Limit.baseChangeMap_isIso` | Each canonical derived base-change map from the limit to a quotient stage is invertible. |

The API combines generic perfect-tower infrastructure with the canonical adic tower only at the
specialization layer. Completeness of the base ring is a structural instance; tower and limit
witnesses remain explicit.
