# Proof Debt: Regular Local Dimension One

The declarations are proposition-valued consequences of Mathlib's canonical regular-local
cotangent-space identity.  No ring, basis, or generator is selected.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DimensionOne` | `IsRegularLocalRing.finrank_cotangentSpace_eq_of_dim` | Specialize `IsRegularLocalRing.iff_finrank_cotangentSpace` and convert the finite natural dimension. |
| `DimensionOne` | `IsRegularLocalRing.finrank_cotangentSpace_eq_one`, `finrank_cotangentSpace_eq_one_of_regular_dim_one` | Record the dimension-one specialization and its source-facing bridge. |
