# Proof Debt: Dedekind-Domain Homological Dimension

`GlobalDimension.lean` adds only canonical Prop-valued instances and their theorem views. It
chooses no resolution, ideal basis, or extension representative.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DedekindDomain/GlobalDimension` | `IsDedekindDomain.idealProjective` | Combine finite presentation of ideals over a Noetherian ring with torsion-freeness, flatness over a Dedekind domain, and projectivity of finitely presented flat modules. |
| `DedekindDomain/GlobalDimension` | `IsDedekindDomain.globalDimensionLEOne` | Use `0 ⟶ I ⟶ R ⟶ R ⧸ I ⟶ 0` to bound every ideal quotient by one, then apply `HasGlobalDimensionLE.of_idealQuotients`. |
| `DedekindDomain/GlobalDimension` | `IsDedekindDomain.injectiveDimension_le_one`, `IsDedekindDomain.ext_subsingleton` | Specialize the generic injective-dimension and higher-Ext consequences of `HasGlobalDimensionLE R 1`. |
