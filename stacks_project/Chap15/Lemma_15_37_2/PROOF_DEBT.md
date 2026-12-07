# Lemma 15.37.2 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingHom.FormallySmooth.toTopologically` | Recalls clause (1), using explicit continuity to pass from algebraic to topological formal smoothness. |
| `RingHom.formallySmoothTopologically_adicSource_iff_discreteSource` | Recalls clause (2), replacing the source adic topology by the discrete source used in the adic predicate. |

Both APIs install topology structures locally and do not require consumers to
manage ambient topology instance diamonds.
