# API Rationale: Lemma 15.98.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.IdealPowerTower.PseudoCoherent.limit` | This ideal-power specialization proves the homotopy limit pseudo-coherent from the first stage and Cartesian transitions. |
| `CategoryTheory.ModuleCat.IdealPowerTower.limit_isDerivedComplete` | The same limit is derived complete by the generic ideal-power tower theorem; the source checks a typed specialization instead of adding an alias. |
| `CategoryTheory.ModuleCat.IdealPowerTower.PseudoCoherent.Limit.baseChangeMap_isIso` | The canonical base-change map recovers every quotient stage and is stated as an `IsIso` property. |

Pseudo-coherence, completeness, and base-change recovery are independent conclusions and remain
separate. `IsAdicComplete I A` is canonical ring structure; the chosen tower and limit cone stay
explicit data.
