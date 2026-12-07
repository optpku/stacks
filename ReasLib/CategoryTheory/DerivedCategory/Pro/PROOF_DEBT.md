# Sequential Derived Pro-Object Proof Debt

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Pro/Sequential/Homology/Value` | `Homology.existsValue`, `Homology.essentiallyConstant`, `Homology.hasValueZero` | Induct through a finite cohomological amplitude using truncation triangles and map the resulting value through each homology functor. |
| `DerivedCategory/Pro/Sequential/Homology/Isomorphism` | `Homology.toHom_isIso`, `Homology.toHom_isIso_iff`, `Homology.quotientToHom_isIso`, `Homology.hasRepresentativeInverse` | Form a cone tower, prove it pro-zero degreewise, and apply the distinguished sequential pro-isomorphism criterion. The primary statements use the realized `SequentialHom.ofNatTrans`; quotient and concrete representative-inverse formulations are companions. |
