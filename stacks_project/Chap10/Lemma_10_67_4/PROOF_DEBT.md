# API integration rationale: Lemma 10.67.4

The restriction-of-scalars step now calls `associatedPrimes.Restriction.eq_image_comap`, the
canonical radical-associated-prime owner. The old root spelling remains in ReasLib only for other
unmigrated consumers. The explicit Mathlib localization import owns
`Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes`, which is used by the
faithful quotient argument; it is not recreated in the chapter.
