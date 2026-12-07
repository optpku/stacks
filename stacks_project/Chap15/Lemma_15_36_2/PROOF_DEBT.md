# Lemma 15.36.2 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingHom.AdicContinuous.continuous_iff_exists_pos` | Matches topological continuity between the two canonical adic topologies with a positive-power ideal containment. |

The owner keeps `AdicContinuous` independent of ambient topology instances and
installs the two adic topologies only inside the equivalence. A positive natural
number is used in this source-facing form so the witness is a genuine ideal
power rather than the zeroth power.
