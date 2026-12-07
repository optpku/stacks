# API Rationale: Example 15.94.4

| Recalled API | Design reason |
|---|---|
| `PadicPolynomialCompletion.substitution` | The substitution map is the canonical concrete morphism whose cokernel gives the counterexample. |
| `PadicPolynomialCompletion.substitutionCokernel` | Naming the cokernel produces a stable module object rather than an existential counterexample. |
| `PadicPolynomialCompletion.substitutionCokernel_isDerivedComplete` | Derived completeness is a separate positive theorem about the concrete module. |
| `PadicPolynomialCompletion.geometricTruncation` | Finite truncations are explicit approximation data for the formal geometric series. |
| `PadicPolynomialCompletion.geometricToQuotient` | The quotient-stage maps turn the truncations into a compatible inverse-system element. |
| `PadicPolynomialCompletion.geometricToQuotient_compatible` | Compatibility is separated as a proof so the concrete maps do not contain opaque evidence. |
| `PadicPolynomialCompletion.geometricSeries` | The compatible family is bundled as an explicit completion element used to witness nonseparatedness. |
| `PadicPolynomialCompletion.geometricSeries_eval` | The evaluation formula is the computational specification of that concrete completion element. |
| `PadicPolynomialCompletion.geometricClass` | Passing the series to the substitution cokernel yields the named obstruction class. |
| `PadicPolynomialCompletion.geometricClass_ne_zero` | Nonvanishing is isolated from construction and proves the obstruction is genuine. |
| `PadicPolynomialCompletion.geometricClass_mem_pow` | Membership in every power gives the exact failure of adic separatedness. |
| `PadicPolynomialCompletion.substitutionCokernel_not_isAdicComplete` | The final theorem packages nonzero power intersection as failure of classical adic completeness. |

Concrete maps, truncations, compatible families, and classes are explicit definitions; all
compatibility, evaluation, nonvanishing, and completeness claims are Prop-valued. This makes the
counterexample auditable and reusable without proof-driven data selection.
