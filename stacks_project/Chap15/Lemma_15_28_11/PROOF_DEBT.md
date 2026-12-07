# Lemma 15.28.11 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.Family.snocMul_exists_homotopyEquiv` | Provides the finite-family final-entry specialization in the exact form used by the text. |
| `KoszulComplex.coprodScalarMul_exists_homotopyEquiv` | Exposes the linear-form core from which the family statement is derived. |

The family prefix and two scalars are explicit; the connecting map remains
existential rather than becoming arbitrary exported data.
