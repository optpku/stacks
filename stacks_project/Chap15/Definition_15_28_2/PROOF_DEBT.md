# Definition 15.28.2 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `koszulLinearForm` | Converts a finite family into the canonical linear form on the finite free module without exporting an enumeration. |
| `KoszulComplex.family` | Names the resulting generic Koszul complex and remains the primary API behind notation. |
| `KoszulComplex.powerComplex` | Fixes the zero-based `n + 1` power convention used by later inverse systems. |

The scoped notation is a presentation view only; downstream imports can rely
on stable named declarations.
