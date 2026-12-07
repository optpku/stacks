# API Rationale: Lemma 15.90.15

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.tensorBaseChangeFunctor` | Explicit middle vertical functor in the formal-gluing base-change diagram. |
| `LocalizedModule.Away.FormalGluing.canTensorBaseChangeIso` | Natural isomorphism witnessing commutativity of the canonical-gluing square. |
| `LocalizedModule.Away.FormalGluing.h0TensorBaseChange` | Natural comparison for the degree-zero square. |
| `LocalizedModule.Away.FormalGluing.h0TensorBaseChange_app_isIso` | Pointwise invertibility theorem under the two flatness hypotheses. |

The functor and two comparisons are explicit data.  Invertibility is proved only for the H0
comparison and does not cause an alternative comparison to be selected from `IsIso`.
