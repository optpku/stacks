# API Rationale: Lemma 15.91.3

| Recalled API | Design reason |
|---|---|
| `PrimeSpectrum.BeauvilleLaszlo.coverMap` | The map is reusable concrete data: it packages the two spectrum branches as a `Sum`, the canonical type-level disjoint union. |
| `PrimeSpectrum.BeauvilleLaszlo.coverMap_surjective_of_principalQuotientMap_bijective` | Surjectivity is the exact topological consequence of the explicit quotient comparison and therefore remains a theorem over the generic map. |
| `PrimeSpectrum.BeauvilleLaszlo.coverMap_principalAdicCompletion_surjective` | This removes a routine quotient witness for the canonical principal-adic completion while retaining the generic theorem as the owner core. |

The quotient bijectivity proof is explicit rather than an instance because different maps may carry
different comparison evidence. No finite-type, Noetherian, or nontrivial hypotheses are added: the
cover statement only needs the commutative-ring spectrum and the stated quotient comparison.
