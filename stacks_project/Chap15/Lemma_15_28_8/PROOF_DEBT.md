# Lemma 15.28.8 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.Family.truncateLastIsoCofiber` | Gives the final-generator cofiber statement directly for a `Fin (r + 1)` family. |
| `KoszulComplex.Family.snocLinearEquiv` | Owns the canonical coordinate split behind the specialization. |
| `KoszulComplex.Family.snocCoprodIso` | Separates finite-coordinate reindexing from the generic coproduct-scalar cofiber theorem. |

All maps are explicit canonical coordinate maps; no family decomposition is
selected existentially.
