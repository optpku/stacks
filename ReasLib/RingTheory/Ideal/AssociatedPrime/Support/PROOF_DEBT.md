# API rationale: minimal support and associated primes

| API | Design reason |
| --- | --- |
| `Module.minimal_support_mem_associatedPrimes` | Fine-grained forward elimination; it uses the weakest Noetherian assumptions and does not force module finiteness. |
| `associatedPrimes.minimal_point_iff_minimal_support` | Canonical symmetric owner on `PrimeSpectrum R`; both `Minimal` predicates now have the same carrier and order. |
| `associatedPrimesOfModule.minimal_point_iff_minimal_support` | Exact-annihilator companion with identical point modeling, obtained under the Noetherian comparison of the two associated-prime notions. |
| `minimal_support_iff_minimal_associatedPrimes` | Source-compatible ideal-level bridge retaining Proposition 10.63.6's finite-module hypothesis; new infrastructure should use the point-level owner. |

All declarations are proposition-valued proof units.  No prime point, ideal, module element, or
filtration datum is selected by `sorry`.
