# API Rationale: Lemma 15.109.2

| Recalled API | Design reason |
|---|---|
| `IsHenselizationOf.Completion.Comparison.branchNumber_eq_minimalPrimes_iff_radical_map_isPrime` | Equality of branch counts is characterized by primality of radicals of extended minimal primes, the exact pointwise obstruction. |

The theorem is an equivalence for the canonical completion comparison and introduces no finite
enumeration or inverse prime map.  The radical/primality condition is exposed in existing ideal
predicates for direct localization use.
