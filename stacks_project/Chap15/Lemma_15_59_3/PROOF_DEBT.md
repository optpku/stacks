# Lemma 15.59.3 integration

| Recalled API | Design reason |
|---|---|
| `CochainComplex.IsKFlat.extendScalars` | The reusable owner lives with ModuleCat change of rings and reuses the projection formula. Its present commutative-ring boundary is explicit; a noncommutative version would require a side-aware bimodule tensor API rather than silently weakening this statement. |
