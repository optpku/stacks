# Lemma 15.71.6 integration

| Recalled API | Design reason |
| --- | --- |
| `ShortExact.isIdealProjective_X₁` | Source predicate transport from quotient to syzygy when the middle term is projective. |
| `ShortExact.projectiveFactorIdeal_le_X₁` | Strong module statement comparing all good scalars. |
| `ShortExact.idealProjective_X₁` | Generic linear-abelian owner independent of module-specific ideals. |
| `ShortExact.mk₀_comp_extClass_eq_zero_iff` | Covariant lifting obstruction used by Ext reconstruction. |
| `ShortExact.extClass_comp_mk₀_eq_zero_iff` | Contravariant extension obstruction needed for the syzygy direction. |

The actual lifts remain existential propositions, and the facade selects no morphism or extension
representative.
