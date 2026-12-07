# API rationale: Lemma 10.61.4

| API use | Design reason |
| --- | --- |
| Removed `exists_nat_ringKrullDim_of_local_noetherian_ring` | Natural-valued finite Krull dimension belongs to the ambient Krull-dimension owner; the chapter no longer exports a duplicate helper. |
| `PrimeSpectrum.quotientOrderIsoIci` | The order isomorphism is the reusable owner for the identification of `Spec (R / p)` with the primes above `p`; it preserves specialization order rather than only cardinality. |
| `PrimeSpectrum.infinite_quotient_iff_Ici` | This is the intended proof-facing consequence for the Jacobson argument; it avoids rebuilding an injection between spectrum subtypes when the deferred proof is discharged. |
| `PrimeSpectrum.infinite_maximalSpectrum_iff_infinite_primeSpectrum` | Dimension-one spectrum infinitude is symmetric and now lives in the prime-spectrum owner, replacing the chapter's finite-spectrum contradiction. |
| `PrimeSpectrum.quotient_basicOpen_eq_singleton_bot` / `localizationAtPrime_basicOpen_eq_singleton_bot` | These generic basic-open bridges are independent of the chapter's Noetherian Jacobson argument and are therefore exported from ReasLib. |
| `PrimeSpectrum.height_eq_one_of_basicOpen_eq_singleton_bot` | The height consequence is a reusable Noetherian-domain bridge; the chapter no longer owns a duplicate helper. |

When the second theorem's proof debt is discharged, its derived `Infinite (PrimeSpectrum A)`
instance should remain proof-local: it depends on the current obstruction prime and is not
canonical ambient structure that can be registered globally.
