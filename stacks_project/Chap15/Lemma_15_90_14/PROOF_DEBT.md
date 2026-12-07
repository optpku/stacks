# API Rationale: Lemma 15.90.14

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.h0LeftQuasiInverse_of_flat_of_span_eq_top` | Left quasi-inverse natural isomorphism for a genuine principal-open cover. |
| `LocalizedModule.Away.FormalGluing.h0RightQuasiInverse_of_flat_of_span_eq_top` | Right quasi-inverse natural isomorphism for the same cover. |
| `LocalizedModule.Away.FormalGluing.ofModuleFunctor_isEquivalence_of_flat_of_span_eq_top` | Bundled equivalence property derived from the two explicit quasi-inverse isomorphisms. |

Both orientations are named concrete data because downstream component calculations use them.  The
`IsEquivalence` conclusion is a law about the existing functor, not a new equivalence datum.
