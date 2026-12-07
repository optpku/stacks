# Lemma 15.30.16 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `MvPolynomial.isRegular_linearForm_of_smulFamilyMap_injective` | Uses injectivity of the direct coordinatewise scalar map, the algebraic condition closest to multiplication by the displayed linear form. |
| `MvPolynomial.isRegular_linearForm_of_awayFamilyMap_injective` | Supplies the equivalent principal-open localization-family interface used by Cech-style arguments. |

The polynomial is the explicit sum `sum i, C (a i) * X i`; no redundant
linear-form structure or coefficient wrapper is introduced.
