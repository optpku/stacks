# Lemma 15.39.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `rational_to_mvPowerSeries_formally_smooth_for_madic` | Recalls the characteristic-zero prime-field case. |
| `zmod_to_mvPowerSeries_formally_smooth_for_madic` | Recalls the positive-characteristic prime-field case. |
| `int_to_mvPowerSeries_over_cohenRing_formally_smooth_for_madic` | Recalls the Cohen-ring case without duplicating its canonical coefficient map. |

The owner accepts arbitrary finite variable types and keeps the prime-field
algebra instance local in the positive-characteristic branch.
