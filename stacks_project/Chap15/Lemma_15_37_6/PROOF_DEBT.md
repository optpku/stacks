# Lemma 15.37.6 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingHom.formally_smooth_for_adic_of_le` | Records monotonicity under enlargement of the target ideal directly at the canonical adic predicate. |

The map and both ideals remain explicit; no ambient topological structures are
required from the caller.
