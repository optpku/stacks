# API rationale: associated primes and support

| API | Design reason |
| --- | --- |
| `associatedPrimesOfModule` | Exact-annihilator set owner preserving the Stacks notion without redefining Mathlib's radical-associated predicate. |
| `associatedPrimesOfModule_subset_associatedPrimes` | One-way comparison available without Noetherian hypotheses. |
| `associatedPrimesOfModule_eq_associatedPrimes` | Noetherian bridge proving the two set owners coincide, so downstream APIs can expose parallel exact and Mathlib-facing views. |
| `associatedPrimesOfModule.Restriction.image_comap_subset` | The restriction-of-scalars direction is a functorial family, so its canonical name is nested under the exact associated-prime owner instead of exposing the former generated root name. The deprecated root spelling remains only for consumers that still import the base module directly. |
| `IsAssociatedPrime.mem_support` | Pointwise elimination belongs to Mathlib's predicate owner and avoids rebuilding a `PrimeSpectrum` witness in every consumer. |
| `associatedPrimes.subset_support` | The radical-associated-prime set is Mathlib's canonical owner; the preimage along `PrimeSpectrum.asIdeal` keeps both sides as sets of spectrum points. |
| `associatedPrimesOfModule.subset_support` | The exact-annihilator source notion receives a parallel set API with the same `PrimeSpectrum` modeling. |
| `Module.associatedPrimes_subset_support` | Temporary compatibility surface for existing chapter consumers; new code should use `associatedPrimes.subset_support`. |
| `Module.associatedPrimesOfModule_subset_support` | Temporary compatibility surface for the former chapter name; new code should use `associatedPrimesOfModule.subset_support`. |

The three canonical statements are proposition-valued proof units.  The compatibility declarations
are intentionally not treated as owners and can be removed after downstream callers migrate.
