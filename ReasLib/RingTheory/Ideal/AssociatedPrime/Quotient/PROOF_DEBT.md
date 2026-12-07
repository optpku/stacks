# API rationale: exact associated primes under quotient maps

| API | Design reason |
| --- | --- |
| `associatedPrimesOfModule.Quotient.image_comap_eq` | Quotient contraction is a map-specific operation, so the canonical owner is nested under the exact associated-prime set and the `Quotient` operation namespace. The statement keeps both module structures and the scalar tower explicit because they are the mathematical setup, while `I` remains the only explicit operation argument. |
| `associatedPrimesOfModule.quotient_prime_eq_singleton` | A quotient by a prime ideal has one exact associated prime; this is already at the exact set owner and therefore needs no additional wrapper. |
| `associatedPrimes.exists_quotSMulTop_pow_of_mem_minimalPrimes_sup` | The source 10.72.8 statement is radical-based, so it remains under Mathlib's `associatedPrimes` owner rather than being forced into the exact-annihilator namespace. |

All declarations are proposition-valued; deferred proofs carry no hidden quotient data.
