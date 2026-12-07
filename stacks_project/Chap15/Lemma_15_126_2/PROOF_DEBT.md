# API Rationale: Lemma 15.126.2

| Recalled API | Design reason |
|---|---|
| `IsLocalRing.DimensionOne.MinimalPrime.encard_le_ord` | The number of minimal primes under a principal parameter is bounded by its order, stated with extended cardinality to cover general finite proofs uniformly. |
| `Ring.ord` | The canonical order invariant is recalled as the numerical quantity controlling the branch count. |
| `Ring.ord_pow_le` | The power inequality supplies the arithmetic estimate used to compare a selected parameter power. |

The theorem bounds a set cardinality and does not enumerate minimal primes.  `ord` remains a generic
ring invariant, keeping the dimension-one specialization out of its definition.
