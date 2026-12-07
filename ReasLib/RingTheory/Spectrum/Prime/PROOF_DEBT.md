# Proof debt: prime-spectrum minimal points

The bundled point API below is a proposition-valued bridge over
`Ideal.exists_minimalPrimes_comap_eq`; it introduces no prime, map, or choice
data.

## API design rationale

The ideal-level theorem remains the proof owner because minimal-prime
containment is an ideal statement.  `PrimeSpectrum.exists_isMin_comap_eq_of_mem_range`
is intentionally a bundled-point bridge: callers working on `Spec` can stay
in `PrimeSpectrum` and avoid repeated `asIdeal`/`isMin_iff` conversions.  The
range hypothesis is explicit and the conclusion is an existential point,
rather than a chosen section of `comap`, because such a lift is not canonical.

| Proof unit | Required mathematical content |
|---|---|
| `PrimeSpectrum.exists_isMin_comap_eq_of_mem_range` | Unpack a point in the range to show that `p.asIdeal` is minimal over `ker f`, apply `Ideal.exists_minimalPrimes_comap_eq`, and repackage the resulting minimal prime as a point of `Spec S`. |
| `sup_comap_eq_top_of_disjoint_closure_image_zeroLocus` | Rewrite the closure of the spectrum image and the intersection of zero loci as the zero locus of `I ⊔ J.comap φ`, then use emptiness of that zero locus. |
| `exists_eq_one_mod_ideal_and_image_mem_of_disjoint_closure_image_zeroLocus` | Decompose `1` in `I ⊔ J.comap φ` and pass the two summands to the quotient and contracted-ideal conditions. |
