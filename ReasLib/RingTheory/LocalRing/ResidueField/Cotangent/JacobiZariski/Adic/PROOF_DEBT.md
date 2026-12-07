# Adic residue-field Jacobi-Zariski row: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.H1Cotangent.ResidueField.injective_of_formallySmoothAdic` | Adds exactly the first-arrow injectivity supplied by adic formal smoothness, retaining arbitrary source and target universes. |
| `Algebra.H1Cotangent.ResidueField.row_exact_of_formallySmoothAdic` | Packages the full same-universe `ModuleCat` row for categorical consumers. |

All maps and the remaining exactness facts are owned by lower
Jacobi-Zariski leaves. This adic leaf proves only the extra injectivity and its
row-level consequence, so it does not duplicate conormal or residue-field
base-change maps. The same-universe restriction belongs only to the current
categorical row facade; the atomic injectivity theorem remains polymorphic.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/LocalRing/ResidueField/Cotangent/JacobiZariski/Adic.lean`
have bodies exactly `:= sorry`:

1. `Algebra.H1Cotangent.ResidueField.injective_of_formallySmoothAdic`
2. `Algebra.H1Cotangent.ResidueField.row_exact_of_formallySmoothAdic`
