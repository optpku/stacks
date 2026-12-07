# Proof debt: reduced principal quotients

This manifest tracks the existential results deferred in
`ReasLib.RingTheory.Normal.PrincipalQuotient`.

| Declaration | Proof route | Status |
|---|---|---|
| `IsNormalRing.ReducedPrincipalQuotient.exists_mem_heightOne` | Maximize the height-one branch count among stable deep perturbations and rule out multiplicity greater than one by a DVR correction. | `:= sorry` |
| `IsNormalRing.ReducedPrincipalQuotient.exists_dvd_pow` | Apply the height-one theorem to the minimal primes over `(a)` and use radical membership to obtain a divisible power. | `:= sorry` |
| `IsNormalRing.ReducedPrincipalQuotient.exists_dvd_pow_of_mem_maximalIdeal` | Specialize the arbitrary nonzero-element theorem to the underlying maximal-ideal element. | `:= sorry` |

The elements and exponents are genuinely noncanonical source witnesses and
remain existential; the library does not choose a principal section.
