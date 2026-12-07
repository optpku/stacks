# API Rationale: Lemma 15.105.7

| Recalled API | Design reason |
|---|---|
| `Algebra.TensorSquare.flat_baseChange` | The primitive states base-change stability directly for the tensor-square multiplication map. |
| `Algebra.WeaklyEtale.baseChange` | The class-level companion combines the primitive with ordinary algebra flatness under base change. |

Keeping the map-level theorem separate permits use before a full weakly-etale instance is available.
The companion returns the canonical proposition rather than a chapter-specific structure.
