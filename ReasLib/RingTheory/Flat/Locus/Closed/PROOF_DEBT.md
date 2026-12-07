# Closed subsets of flatness loci: API design and proof debt

## API design reason

`Ideal.zeroLocus_subset_flatOverBaseLocus_iff` is the canonical bridge between a set-level locus
inclusion and its primewise localized-module formulation.  The defining ideal `K` is explicit
selected data, while the ring, algebra, module, and scalar-tower structures are canonical
instances.  Returning an `iff` avoids separate one-way wrappers and lets ascent, descent, and
direct-limit arguments choose the useful orientation.

No Noetherian, finite-module, finite-presentation, or locality assumption is needed: this theorem
only unfolds membership in the existing flatness locus.

## Exact proof-unit manifest

`Ideal.zeroLocus_subset_flatOverBaseLocus_iff` in
`ReasLib/RingTheory/Flat/Locus/Closed.lean` has body exactly `:= sorry`.  Prove it by expanding
`PrimeSpectrum.zeroLocus`, `Module.flatOverBaseLocus`, and set inclusion.
