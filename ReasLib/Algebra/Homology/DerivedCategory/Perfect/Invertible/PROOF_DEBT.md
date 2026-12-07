# Proof Debt: Invertible Derived Objects

All unresolved declarations are propositions or source-genuine existence statements. The leaf
does not choose a global tensor inverse, local shift, decomposition, idempotent, or module as
public data.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Perfect/Invertible` | `DerivedCategory.isInvertibleObject_iff_localizationAway_iso_shift` | Prove the local shifted-unit criterion and its converse by derived localization and Zariski-local detection. |
| `Perfect/Invertible` | `DerivedCategory.IsPerfect.of_isInvertibleObject` | Turn a tensor inverse into an exact pairing and invoke perfectness from exact duality. |
| `Perfect/Invertible` | `DerivedCategory.Invertible.existsShiftedCohomologyDecomposition` | Split the truncation tower using the disjoint local cohomological supports of an invertible perfect object. |
| `Perfect/Invertible` | `DerivedCategory.Invertible.homologyFiniteProjective` | Combine perfectness with the local rank-zero-or-one description to prove finite projectivity of every cohomology module. |
| `Perfect/Invertible` | `DerivedCategory.Invertible.existsRingProductDecomposition` | Convert the finitely many clopen cohomological supports into orthogonal idempotents and identify each restricted cohomology module as invertible over its factor. |
