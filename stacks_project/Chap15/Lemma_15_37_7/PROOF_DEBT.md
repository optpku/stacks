# Lemma 15.37.7 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingHom.FormallySmoothTopologically.comp` | States composition with explicit proofs, while the owner separately supplies a typeclass instance form. |

The chapter recalls the theorem form so proofs do not need to install temporary
formal-smoothness instances.
