# Lemma 15.33.8 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Algebra.H1Cotangent.presentationBaseChangeComparison` | Names the degree `-1` comparison map for a general compatible square. |
| `KaehlerDifferential.baseChangeComparison` | Names the independent degree `0` comparison on differentials. |
| `Algebra.H1Cotangent.presentationBaseChangeComparison_bijective_of_indEtale` | Provides the reusable generic theorem behind the henselization clauses. |
| `KaehlerDifferential.baseChangeComparison_bijective_of_indEtale` | Provides the parallel generic theorem in degree `0`. |
| `Algebra.H1Cotangent.presentationBaseChangeComparison_bijective_of_henselization` | Recalls source clause (1) for henselizations in degree `-1`. |
| `KaehlerDifferential.baseChangeComparison_bijective_of_henselization` | Recalls source clause (2) for henselizations in degree `0`. |
| `Algebra.H1Cotangent.presentationBaseChangeComparison_bijective_of_strictHenselization` | Recalls source clause (3) for strict henselizations in degree `-1`. |
| `KaehlerDifferential.baseChangeComparison_bijective_of_strictHenselization` | Recalls source clause (4) for strict henselizations in degree `0`. |

The chapter keeps the two homological degrees separate and reuses the general
ind-etale owner. Bijectivity is Prop-valued; no inverse or equivalence is chosen
by the recall surface.
