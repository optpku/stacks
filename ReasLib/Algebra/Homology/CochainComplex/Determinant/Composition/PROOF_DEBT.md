# Two-term determinant composition: API design and proof debt

`kernelDifferential`, `apply`, `map`, and `equiv` are explicit data. Their
carriers and maps are given by codomain restriction, short-exact determinant
comparisons, tensor maps, and `LinearEquiv.ofBijective`; no whole data
declaration is replaced by `sorry`. Deferred facts occur only in subtype
membership, finite/projective instance proofs, linearity, bijectivity, and
coherence laws.

## Exact proof-unit manifest

| Declaration | Required mathematical content | Proof body |
|---|---|---|
| `CochainComplex.Determinant.kernelDifferential_mem` | Evaluate the cochain-map square on a degree `-1` kernel element. | `:= sorry` |
| `CochainComplex.Determinant.IsAdmissible.comp` | Compose degreewise surjections and perform the two-stage kernel diagram chase. | `:= sorry` |
| `CochainComplex.Determinant.finite_kernel_of_surjective` | Split the surjection onto a projective target and inherit finiteness on the kernel summand. | `:= sorry` |
| `CochainComplex.Determinant.projective_kernel_of_surjective` | Exhibit the kernel as a direct summand of the projective source. | `:= sorry` |
| `CochainComplex.Determinant.apply_add` | Use additivity of the tensor/Hom determinant formula. | `:= sorry` |
| `CochainComplex.Determinant.apply_smul` | Use scalar linearity of the tensor/Hom determinant formula. | `:= sorry` |
| `CochainComplex.Determinant.map_bijective` | Identify `map` with the underlying map of the Hom-space equivalence induced by the two exact rows and kernel equivalence. | `:= sorry` |
| `CochainComplex.Determinant.equiv_symm_toLinearMap` | Compute the inverse of `LinearEquiv.ofBijective`. | `:= sorry` |
| `CochainComplex.Determinant.map_comp` | Combine short-exact determinant naturality with submodule-tower coherence for the three kernel rows. | `:= sorry` |
