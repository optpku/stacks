# API Rationale: Lemma 15.126.6

| Recalled API | Design reason |
|---|---|
| `exists_dvd_pow_of_mem_maximalIdeal` | In the local setting, a suitable divisor of a power can be found for an element of the maximal ideal. |
| `exists_dvd_pow` | The general companion removes the explicit maximal-ideal premise where the ambient hypotheses already force the required case split. |

Divisors and exponents are existential witnesses, not canonical factorization data.  The sharper
maximal-ideal theorem and ergonomic general wrapper keep their assumptions visible.
