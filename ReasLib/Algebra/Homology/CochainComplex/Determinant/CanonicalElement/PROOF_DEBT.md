# Canonical two-term determinant elements: API design and proof debt

`IsRankZero` is a concrete predicate and `canonical` is the explicit
codomain-restricted exterior-algebra map of the differential. Its non-Prop map
is not selected by a proof or existential witness; `canonical_mem` supplies only
the subtype-membership proof used by that data.

## Exact proof-unit manifest

| Declaration | Required mathematical content | Proof body |
|---|---|---|
| `CochainComplex.Determinant.canonical_mem` | Localize at primes and use equality of local ranks to preserve determinant submodules. | `:= sorry` |
| `CochainComplex.Determinant.canonical_apply` | Compute the codomain-restricted exterior-algebra map. | `:= sorry` |
| `CochainComplex.Determinant.IsRankZero.source` | Compare local ranks through the two short exact kernel rows and the kernel differential equivalence. | `:= sorry` |
| `CochainComplex.Determinant.map_canonical` | Evaluate both exact-row determinant comparisons and the kernel determinant map on exterior generators. | `:= sorry` |
| `CochainComplex.Determinant.equiv_canonical` | Transport `map_canonical` across the inverse determinant equivalence. | `:= sorry` |
