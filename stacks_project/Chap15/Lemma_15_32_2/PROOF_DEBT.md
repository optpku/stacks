# Lemma 15.32.2 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Ideal.IsQuasiRegularIdeal.fg` | Exposes finite generation directly from the weakest ideal regularity condition, hiding only the proof that finitely many principal neighborhoods cover the relevant spectrum. |

No generator family is selected as public data because the source conclusion
is the Prop-valued `Ideal.FG` predicate.
