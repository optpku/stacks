# Proof Debt: Uniform Homological Dimension

`Uniform.lean` contains only Prop-valued consequences of uniform higher-Ext vanishing. It chooses
no resolutions, extension representatives, or derived-category models.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Abelian/HomologicalDimension/Uniform` | `injectiveLE_of_projectiveLE`, `projectiveLE_of_injectiveLE`, `projectiveLE_iff_injectiveLE` | Read a uniform bound on `Ext X Y i` once in the source variable and once in the target variable, then package the two equivalent class views. |
