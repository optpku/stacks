# API rationale: finiteness of exact associated primes

| API | Design reason |
| --- | --- |
| `associatedPrimesOfModule.finite` | The chapter's `Ass(M)` is the exact-annihilator set, so the canonical reusable owner must expose finiteness at that same set-valued namespace. The statement transports Mathlib's `associatedPrimes.finite` across `associatedPrimesOfModule_eq_associatedPrimes` and keeps the source assumptions `[IsNoetherianRing R]` and `[Module.Finite R M]`. |
| `nonZeroDivisors.exists_nonunit_of_infinite_maximalSpectrum` | The finite-type theorem uses only two ring-theoretic inputs after dimension has produced an infinite maximal spectrum: Noetherian finiteness of associated primes and infinitely many maximal ideals. Exposing that core removes the base field, algebra structure, and Krull dimension from the reusable statement. The result belongs to the `nonZeroDivisors` owner because its payload is a regular ring element, not a chosen maximal ideal or associated-prime package. |

The finite-generation assumption is not ambient noise: without it, a Noetherian ring can have a module with infinitely many associated primes. The proof is deferred at the statement stage; no concrete data is introduced.
