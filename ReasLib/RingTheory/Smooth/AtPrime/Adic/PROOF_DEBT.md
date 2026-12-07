# Smoothness at a prime and adic formal smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.smoothAtPrime_iff_formally_smooth_for_adic_localized_map` | Identifies smoothness at a target prime with adic formal smoothness of the canonical induced map on local rings. |

The prime `q` is explicit because it is the geometric point being tested. Both
localizations and the localized ring homomorphism are canonical constructions,
so the API uses `RingHom.localRingHomAt` directly and introduces no chosen
comparison equivalence or local instance. The base Noetherian and finite-type
hypotheses are exactly the finite-presentation context needed by this local
criterion.

## Exact proof-unit manifest

The declaration
`Algebra.smoothAtPrime_iff_formally_smooth_for_adic_localized_map` in
`ReasLib/RingTheory/Smooth/AtPrime/Adic.lean` has body exactly `:= sorry`.
