# API rationale: associated primes over a domain

| API | Design reason |
| --- | --- |
| `associatedPrimesOfModule.eq_singleton_bot` | The mathematical input is not a presentation-specific field: for every nonzero `m`, `Module.IsTorsionFree` over an `IsDomain` forces `Ideal.torsionOf R M m = ⊥`.  The exact-annihilator set is therefore exactly `{⊥}`.  `[Nontrivial M]` is necessary to supply a nonzero witness; it is not reconstructed with a local instance. |
| `associatedPrimes.eq_singleton_bot` | The radical-based owner receives the same conclusion at the weaker `CommSemiring`/`AddCommMonoid` layer.  Keeping the two set-level APIs parallel lets consumers choose the Mathlib predicate without manually transporting through the Noetherian comparison theorem. |

`IsDomain R` is deliberately retained rather than replaced by `Field R`: a domain can have
nonzero prime ideals, so the proof uses `torsionOf_eq_bot_iff_of_noZeroSMulDivisors` and the
primality of `⊥`, not a claim that every prime is bottom.  A field specialization is inferred
through Mathlib's `Module.IsTorsionFree` instance.  These are Prop-valued proof units and add no
concrete data, notation, or local instance.
