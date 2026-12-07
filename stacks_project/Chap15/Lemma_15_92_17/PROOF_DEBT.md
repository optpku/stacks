# API Rationale: Lemma 15.92.17

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.KoszulLimit.tensorSystem` | The powered Koszul tensor inverse system is reusable concrete diagram data. |
| `CategoryTheory.DerivedCategory.KoszulLimit.toStage` | Canonical maps from the object to each stage expose the compatible components used to define the comparison. |
| `CategoryTheory.DerivedCategory.KoszulLimit.Comparison` | The structure packages a chosen limit object, cone evidence, and normalized comparison map so they remain coherent. |
| `CategoryTheory.DerivedCategory.KoszulLimit.Comparison.isDerivedLimit` | The projection exposes the limit proof separately from the comparison's concrete data. |
| `CategoryTheory.DerivedCategory.KoszulLimit.isDerivedComplete_iff_isIso` | The source theorem states that completeness is exactly invertibility of the canonical normalized comparison, not merely existence of some isomorphism. |

The tower and stage maps are canonical; a limit comparison necessarily carries chosen cone data and
is therefore bundled with its proof. The final criterion uses `IsIso` on that explicit map, keeping
the concrete-data and proposition boundary auditable.
