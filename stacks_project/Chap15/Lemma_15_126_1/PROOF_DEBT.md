# API Rationale: Lemma 15.126.1

| Recalled API | Design reason |
|---|---|
| `IsLocalRing.DimensionOne.principalPowerLength_le` | In a one-dimensional local ring, the quotient length by a principal power is bounded by exponent times the element order. |
| `IsLocalRing.DimensionOne.principalPowerLength_eq_of_mem_nonZeroDivisors` | For a non-zero-divisor the bound becomes an equality, isolating the regular-parameter case. |
| `Ring.ord_pow_le` | Order is sublinear under powers in the general setting, supplying the inequality used by the length estimate. |
| `Ring.ord_mul_le` | The multiplicative order inequality is exposed atomically for repeated factor arguments. |
| `Ring.ord_pow` | Under the appropriate regularity hypotheses, the exact power formula gives the sharp arithmetic relation. |

Length theorems live at the dimension-one local level; order inequalities are generic ring
infrastructure.  Equality requires the non-zero-divisor hypothesis explicitly rather than being
built into the definition of `ord`.
