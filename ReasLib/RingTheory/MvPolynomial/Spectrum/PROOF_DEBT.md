# Multivariate polynomial spectrum images: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `MvPolynomial.range_comap_quotient_eq_zeroLocus_iInf_eval` | 5/5 | The statement exposes the precise image of the quotient spectrum as a zero locus.  The finite coordinate type, degree family, roots, and ideal containment are explicit because they determine the finite family of evaluation maps and are not canonical instances. | `:= sorry` |

The API remains at `[CommRing R]`; it does not add Noetherian, finite-type, domain, or nontrivial
assumptions.  The hypothesis `hJ` is a proposition-valued containment condition rather than an
instance.  The right-hand ideal is an indexed infimum of mapped ideals, preserving the scheme-
theoretic information needed by later zero-locus arguments instead of replacing it with a chosen
finite enumeration or a set-level approximation.

The owner intentionally keeps the source-shaped `Fin n` coordinates.  There is currently no
downstream evidence that a more abstract finite index type would simplify use, while this shape
connects definitionally to the split presentation produced by tag `0531`.

## Exact proof-unit manifest

`MvPolynomial.range_comap_quotient_eq_zeroLocus_iInf_eval` is declared in
`ReasLib/RingTheory/MvPolynomial/Spectrum.lean` with body exactly `:= sorry`.  Prove both set
inclusions by the quotient-spectrum image theorem and prime-ideal membership, choosing one root in
each coordinate for the reverse direction.  The declaration is proposition-valued and introduces
no concrete data owner.
