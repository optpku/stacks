# API rationale: associated primes of prime filtrations

| API | Design reason |
| --- | --- |
| `PrimeFiltration.minimal_primeFactor_iff_minimal_support` | Existing intrinsic comparison between a filtration's factor set and module support. |
| `PrimeFiltration.minimal_primeFactor_iff_minimal_associatedPrimePoints` | Composes the support comparison with the canonical `PrimeSpectrum` associated-prime owner, eliminating private ideal/subtype `Minimal` bridges. |
| `PrimeFiltration.minimal_primeFactor_iff_minimal_exactAssociatedPrimePoints` | Parallel exact-annihilator view for source-facing arguments; it uses the same bundled prime carrier. |

The new declarations are proposition-valued coherence statements.  The filtration, factor set, and
successive quotient data remain owned by the existing explicit definitions.
