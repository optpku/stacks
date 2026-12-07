# API Rationale: Remark 15.112.6

| Recalled API | Design reason |
|---|---|
| `integralClosure.moduleFinite_of_fractionField` | A finite fraction-field extension gives module-finiteness of the integral closure over the base DVR. |
| `integralClosure.isDedekindDomain_fractionRing` | The integral closure receives the canonical Dedekind-domain structure. |
| `integralClosure.Ramification.finrank_eq_sum` | Fraction-field degree is expressed as the finite sum of ramification indices times residue degrees over branches. |
| `integralClosure.Henselian.primesOver_eq_singleton` | Henselianity collapses the prime fiber over the maximal ideal to a singleton. |

Finiteness, Dedekind structure, the numeric formula, and prime uniqueness are atomic reusable facts.
The sum theorem uses canonical branch invariants and does not enumerate primes globally; the
Henselian theorem states singleton equality rather than selecting the unique prime.
