# Lemma 15.37.9 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingHom.formally_smooth_for_adic_of_split_baseChange` | Isolates the exact split-descent hypothesis as existence of an `R`-linear left inverse. |

The theorem deliberately asks only for a module retraction, not a ring
retraction or faithfully flat structure. The retraction remains existential
Prop data and is not installed as an instance.
