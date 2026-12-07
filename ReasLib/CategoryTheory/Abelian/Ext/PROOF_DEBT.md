# Extension-class lifting criteria

| API | Reuse | Design reason |
| --- | --- | --- |
| `ShortExact.mk₀_comp_extClass_eq_zero_iff` | 5/5 | Covariant obstruction theorem: pullback of the short exact extension class vanishes exactly when a map into the quotient lifts through the middle term. |
| `ShortExact.extClass_comp_mk₀_eq_zero_iff` | 5/5 | Contravariant symmetric obstruction theorem: pushout vanishing exactly when a map from the kernel extends through the middle term. |

Both statements retain the actual lift as an existential under `Prop`; no morphism is selected as
public data.  Their exact statement-stage proof units live in
`ReasLib/CategoryTheory/Abelian/Ext/ShortExact.lean`.
