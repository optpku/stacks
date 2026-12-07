# Quotient-power flatness on a closed subset: API design and proof debt

## API design reason

`Module.Flat.QuotientPowers.zeroLocus_add_subset_flatOverBaseLocus` globalizes the prime-local
owner `Module.Flat.QuotientPowers.atPrime`.  The two ideals remain separate explicit inputs: `I`
belongs to the base ring and controls quotient powers, while `J` belongs to the algebra and only
cuts down the closed subset.  Combining them prematurely into one ideal would lose this variance
and make the quotient-power hypothesis unusable.

Noetherianity of both rings and finiteness of `M` are retained because they are the hypotheses of
the local quotient-power criterion.  The hypothesis is quantified only over primes in the chosen
zero locus, rather than imposing global quotient-power flatness at unrelated primes.

## Exact proof-unit manifest

`Module.Flat.QuotientPowers.zeroLocus_add_subset_flatOverBaseLocus` in
`ReasLib/RingTheory/Flat/Locus/QuotientPowers.lean` has body exactly `:= sorry`.  For each prime in
the zero locus, extract `I.map (algebraMap R S) ≤ q.asIdeal`, apply
`Module.Flat.QuotientPowers.atPrime`, and use the closed-locus membership bridge.

The chapter theorem previously carried a complete proof of exactly this primewise argument.  The
single row is migration debt from replacing chapter-local notation and helper lemmas by the
canonical `QuotientPowers` and flat-locus owners.
