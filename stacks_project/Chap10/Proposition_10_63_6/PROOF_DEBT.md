# API rationale: Proposition 10.63.6

| Surface | Design reason |
| --- | --- |
| `associatedPrimes.minimal_point_iff_minimal_support` | Reusable symmetric owner; both predicates live on `PrimeSpectrum R` and no finite-module hypothesis is needed. |
| `PrimeFiltration.minimal_primeFactor_iff_minimal_associatedPrimePoints` | Reusable filtration companion formed at the same bundled-prime layer. |
| `PrimeFiltration.minimalSupportTFAE` | Source-facing three-condition presentation.  It keeps the textbook finite-module assumption and a short name under the filtration namespace. |
| `minimal_support_iff_minimal_associatedPrimes` | Compatibility view for existing ideal-level consumers; new proofs should use the point-level iff. |

The TFAE is presentation glue rather than a new owner.  No filtration or prime factor is chosen by
its deferred proof.
