# 15.11.6.4 API rationale

This facade has no independent proof unit.

| Recalled API | Design reason |
|---|---|
| `Ideal.HasIntegralAlgebraIdempotentLifting.exists_integralClosureProductEquiv_of_etaleSection` | Attaching the result to explicit lifting evidence is weaker and more reusable than requiring `HenselianRing`; the existential conclusion selects no persistent product equivalence. |
