# Proof Debt: Noetherian Jacobson Criteria

The general prime-over criterion is the canonical owner because it exposes the actual spectrum
condition without baking a numerical Krull-dimension bound into every caller.  The dimension-one
domain theorem is retained as a separate convenience/source view; it has the exact extra domain,
infinite-spectrum, and `ringKrullDim R = 1` assumptions from 00KX.

Both declarations are proposition-valued and use only explicit spectrum hypotheses.  No
`IsJacobsonRing` or `Infinite` fact is registered as a new instance, and no local notation is
needed.  `PrimeSpectrum` is used directly so the owner is independent of Chapter 10's textbook
packaging.

| Proof unit | File | Body | API design reason |
|---|---|---|---|
| `IsJacobsonRing.of_prime_isMaximal_or_infinite_primesOver` | `ReasLib/RingTheory/Jacobson/Noetherian.lean` | `:= sorry` | General reusable criterion; keeps the prime-over disjunction explicit and reusable for localizations. |
| `IsJacobsonRing.of_ringKrullDim_eq_one_of_infinite` | `ReasLib/RingTheory/Jacobson/Noetherian.lean` | `:= sorry` | Atomic dimension-one specialization matching the source clause without making it the root API. |
| `isJacobsonRing_of_isNoetherianRing_of_ringKrullDim_eq_one_of_infinite_primeIdeals` | `stacks_project/Chap10/Lemma_10_61_4.lean` | `:= sorry` | Source-facing bridge retaining the original root name and 00KX label. |
| `isJacobsonRing_of_isNoetherianRing_of_primeIdeal_isMaximal_or_infinite_primesOver` | `stacks_project/Chap10/Lemma_10_61_4.lean` | `:= sorry` | Source-facing bridge for the general criterion; downstream uses the namespaced owner. |
