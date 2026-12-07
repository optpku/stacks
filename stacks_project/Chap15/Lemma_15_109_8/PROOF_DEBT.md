# API Rationale: Lemma 15.109.8

| Recalled API | Design reason |
|---|---|
| `NagataRing.of_geometricallyNormalFormalFibers` | Geometric normality of formal fibers yields the canonical Nagata ring class as an independent structural consequence. |
| `BranchNumber.eq_completion_minimalPrimes_of_geometricallyNormalFormalFibers` | The ordinary branch theorem identifies completion minimal primes and hence preserves branch count. |
| `GeometricBranchNumber.eq_completion_of_geometricallyNormalFormalFibers` | The geometric companion records strict-Henselization branch invariance. |

Nagata structure and the two branch equalities are separate because each has independent consumers.
Formal-fiber normality stays an ambient proposition; no normalization, prime bijection, or branch
enumeration is selected in the public API.
