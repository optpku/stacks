# Proof debt: top-dimensional minimal-prime bound

This manifest tracks the cardinality inequality deferred in
`ReasLib.RingTheory.Ideal.HilbertSamuel.MinimalPrime`.

| Declaration | Proof route | Status |
|---|---|---|
| `IsLocalRing.IsSystemOfParameters.topDim_encard_le_length` | Treat dimension zero directly by multiplicity, and in positive dimension transfer the leading coefficient through the reduced diagonal before applying the same bound. | `:= sorry` |

The theorem counts the canonical set `minimalPrimes.topDim R`; it does not
enumerate or choose any minimal primes.
