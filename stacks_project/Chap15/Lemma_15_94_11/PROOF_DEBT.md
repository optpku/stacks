# API Rationale: Lemma 15.94.11

| Recalled API | Design reason |
|---|---|
| `Ideal.powerIntersection_pow_two_pow_eq_bot_of_isDerivedComplete` | The theorem retains the generator count in the exponent `2^r`, exposing the quantitative nilpotence bound obtained from derived completeness. |

A concrete finite generating family remains an explicit witness rather than an instance because its
cardinality controls the bound. The conclusion is ideal-theoretic and reusable independently of
the later reduced-ring completion theorem.
