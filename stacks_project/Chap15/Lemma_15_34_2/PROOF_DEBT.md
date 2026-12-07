# Lemma 15.34.2 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Algebra.H1Cotangent.liftBaseChange_map_injective` | Recalls the field-specific injectivity of the left edge. |
| `Algebra.H1Cotangent.exact_map_δ` | Reuses the canonical exactness owner at first cotangent homology. |
| `Algebra.H1Cotangent.exact_δ_mapBaseChange` | Reuses the next exactness clause without a chapter wrapper. |
| `KaehlerDifferential.exact_mapBaseChange_map` | Reuses the degree `0` exactness clause. |
| `KaehlerDifferential.map_surjective` | Reuses the canonical final surjectivity theorem. |

Only the missing left-edge theorem is owned by the field-specific ReasLib leaf;
the other four clauses remain attached to their general Mathlib maps. No
finite-type assumption is added to the tower of fields.
