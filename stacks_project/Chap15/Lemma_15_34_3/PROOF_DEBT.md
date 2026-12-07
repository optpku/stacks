# Lemma 15.34.3 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KaehlerDifferential.finiteDimensional_ker_baseFieldComparison` | Recalls clause (1) for the degree `0` kernel. |
| `KaehlerDifferential.finiteDimensional_cokernel_baseFieldComparison` | Recalls clause (2) for the degree `0` cokernel. |
| `Algebra.H1Cotangent.finiteDimensional_ker_baseFieldComparison` | Recalls clause (3) for the degree `-1` kernel. |
| `Algebra.H1Cotangent.finiteDimensional_cokernel_baseFieldComparison` | Recalls clause (4) for the degree `-1` cokernel. |
| `Algebra.baseFieldComparison_eulerCharacteristic_eq_trdeg_sub_trdeg` | Recalls clause (5) as the alternating kernel-cokernel Euler characteristic. |

The comparison maps themselves live in ReasLib and are shared by all five
claims. The chapter does not select bases for kernels or quotient cokernels and
does not repeat the square's algebra or scalar-tower data.
