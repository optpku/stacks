# 15.11.6.3 API rationale

This facade has no independent proof unit.

| Recalled API | Design reason |
|---|---|
| `Algebra.Etale.exists_integralClosureQuotientEquiv_of_section` | The quotient-factor theorem is separate from the full product decomposition because intermediate arguments need exactly the `A/I` factor and should not retain a complementary-factor witness. |
