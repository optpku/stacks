# API Rationale: Example 15.9.7

| Recalled API | Design reason |
|---|---|
| `Algebra.EtaleFactorization.ModFour.ideal` | The mod-four ideal is named data fixing the counterexample's base quotient. |
| `Algebra.EtaleFactorization.ModFour.factor` | The explicit factor is the canonical polynomial used by the example. |
| `Algebra.EtaleFactorization.ModFour.factor_sq` | Its square formula records the concrete quotient factorization. |
| `Algebra.EtaleFactorization.ModFour.factor_isCoprime` | Coprimality shows the factorization meets the usual Hensel-style premise. |
| `Algebra.EtaleFactorization.ModFour.factor_leadingCoeff_not_isUnit` | Noninvertibility of the leading coefficient isolates exactly why the positive lifting theorem does not apply. |
| `Algebra.EtaleFactorization.ModFour.no_etale_factorization_lift` | The final theorem packages failure of every etale factorization lift. |

Concrete ideal and polynomial data are explicit; the impossibility theorem demonstrates that the
unit-leading-coefficient hypothesis is essential.
