# API Rationale: Lemma 15.116.5

| Recalled API | Design reason |
|---|---|
| `DVR.RamificationElimination.Square` | The compatible DVR and fraction-field square is bundled as one explicit object so every map and scalar-tower law has a stable, coherent owner. |
| `DVR.RamificationElimination.exists_square` | Existence is proposition-valued because the elimination square is not canonical; callers select a witness only inside the proof that needs it. |

The square is reusable ReasLib data, not a chapter-specific structure.  Its existence theorem does
not register the selected algebra maps or fraction fields as global instances, so independent
choices cannot conflict.
