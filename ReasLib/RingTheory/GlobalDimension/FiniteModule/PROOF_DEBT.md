# Proof Debt: Finite-Module Tests for Global Dimension

The owner adds only Prop-valued characterizations and chooses no modules, resolutions, or
filtrations.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `FiniteModule` | `HasGlobalDimensionLE.iff_finiteModules`, `HasGlobalDimensionLE.tfae_finite_idealQuotients` | Specialize a global bound to finite modules. Conversely specialize the finite-module family to ideal quotients and apply `HasGlobalDimensionLE.iff_idealQuotients`; assemble the two binary criteria into `List.TFAE`. |
