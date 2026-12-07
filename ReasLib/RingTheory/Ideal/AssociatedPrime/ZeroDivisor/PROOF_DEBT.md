# API rationale: exact associated primes and zero divisors

| API | Design reason |
| --- | --- |
| `associatedPrimesOfModule.biUnion_eq_zero_divisors` | The source notion is exact annihilation, while Mathlib's theorem is named `biUnion_associatedPrimes_eq_zero_divisors` for the radical-based owner. A parallel theorem in the exact namespace gives downstream proofs a direct, symmetric elimination rule and avoids repeated set rewriting through `associatedPrimesOfModule_eq_associatedPrimes`. |
| `associatedPrimesOfModule.biUnion_eq_compl_regular` | The complement form mirrors the existing weak-association API and lets regular-element statements consume the exact owner without an ad hoc set-complement rewrite. It is a companion, not a second data owner. |

The `[IsNoetherianRing R]` assumption is retained exactly: the converse direction uses an associated prime of the nonzero annihilator submodule and is not valid for arbitrary rings. No finite-module assumption is needed, matching the source statement and Mathlib theorem.
