# API Rationale: Lemma 15.97.2

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.etaDeterminantalIdeal_eq_unit_mul_of_bounded` | The bounded formula exposes the exact unit factor relating eta and the original determinantal ideal. |
| `CochainComplex.BerthelotOgus.Int.etaDeterminantalIdeal_eq_unit_mul` | The general convenience theorem removes bounded-model bookkeeping while preserving the unit-multiple conclusion. |

A unit multiplier is explicit witness data in the proposition, not normalized away by choosing a
generator of the ideal. This keeps the statement valid over general commutative rings.
