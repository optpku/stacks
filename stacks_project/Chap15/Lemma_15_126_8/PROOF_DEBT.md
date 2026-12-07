# API Rationale: Lemma 15.126.8

| Recalled API | Design reason |
|---|---|
| `IsLocalRing.IsSystemOfParameters.topDim_encard_le_length` | The number of top-dimensional minimal primes is bounded by the quotient length of a parameter system. |
| `minimalPrimes.topDim` | Top-dimensional minimal primes are a named subset, avoiding repeated dimension predicates and filters. |
| `minimalPrimes.mem_topDim_iff` | The membership characterization is the elementwise interface for the abstract subset. |

The theorem counts a canonical set and does not enumerate its primes.  Naming `topDim` separately
makes the dimension filter reusable beyond this length bound.
