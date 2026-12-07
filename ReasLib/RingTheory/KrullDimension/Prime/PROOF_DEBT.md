# API rationale: prime quotients and upper intervals

| API | Design reason |
| --- | --- |
| `PrimeSpectrum.zeroLocus_eq_Ici` | Identifies the set-theoretic zero locus of a prime ideal with its order-theoretic upper interval. |
| `PrimeSpectrum.quotientOrderIsoIci` | Composes Mathlib's canonical quotient-spectrum order isomorphism with that identification.  The owner retains order, rather than exposing only an injection or a cardinality consequence. |
| `PrimeSpectrum.quotientOrderIsoIci_apply` | Hides the composed subtype transports and exposes the mathematical point map as contraction along `Ideal.Quotient.mk`. |
| `PrimeSpectrum.infinite_quotient_iff_Ici` | Gives typeclass-facing consumers a direct equivalence without rebuilding a local injection; it is a consequence of the order-isomorphism owner, not a competing representation. |
| `PrimeSpectrum.infinite_maximalSpectrum_iff_infinite_primeSpectrum` | In dimension at most one, the only possible non-maximal prime is the generic point.  The symmetric iff lets consumers transfer infinitude between the two canonical spectrum owners without a chapter-local finite-spectrum argument. |
| `PrimeSpectrum.quotient_basicOpen_eq_singleton_bot` | Packages the canonical quotient-spectrum transport of a locally closed point; it deliberately drops the chapter's unused Noetherian assumption. |
| `PrimeSpectrum.localizationAtPrime_basicOpen_eq_singleton_bot` | States stability of a generic singleton basic open under localization at an arbitrary prime of a domain. |
| `PrimeSpectrum.height_eq_one_of_basicOpen_eq_singleton_bot` | Exposes the reusable Noetherian height-one consequence without relying on Mathlib-private `primeHeight` implementation lemmas. |

The order-isomorphism maps are deterministic compositions of Mathlib owners.  Its axiom audit may
still report `sorryAx` through the Prop-valued equality proof supplied to `OrderIso.setCongr`; no
prime, inverse map, or carrier is selected by `sorry` or `Classical.choice`.  The other deferred
units are pointwise and cardinality propositions.
