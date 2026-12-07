# Proof Debt: Determinant Lines of Short Exact Rows

This manifest covers the canonical short-exact determinant owners for tags `0FJB` and `0FJC`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `CategoryTheory.ShortComplex.ShortExact.existsUnique_determinantTensorIso` | Split the row through projectivity of the right term, transport the product determinant equivalence to the middle term, prove the wedge formula, and prove uniqueness by tensor-product induction and determinant-map extensionality. | `:= sorry` existence-and-uniqueness proposition |
| `CategoryTheory.ShortComplex.ShortExact.determinantTensorIso_spec` | Project the defining formula from the unique-existence witness selected by `determinantTensorIso`. | `:= sorry` specification proposition |
| `CategoryTheory.ShortComplex.ShortExact.determinantTensorIso_naturality_apply` | Compare both composites after determinant inclusion, use `mapIso_ι`, exterior-map functoriality, and the component equations of the short-complex isomorphism, then invoke uniqueness of the determinant comparison. | `:= sorry` naturality proposition |
| `Module.Determinant.shortComplexOfExact_zero` | Reassociate the lifted composite, cancel the adjacent `ULift.moduleEquiv` inverse pairs, and use the zero-composite consequence of `Function.Exact`. | `:= sorry` structure-law proposition |
| `Module.Determinant.shortComplexOfExact_shortExact` | Transport injectivity, surjectivity, and exactness across the three `ULift.moduleEquiv` equivalences and apply the short-complex exactness criterion. | `:= sorry` proposition |
| `Module.Determinant.existsTensorIsoOfExact` | Apply the bundled short-exact comparison to `shortComplexOfExact`, transport its three determinant lines back through `mapIso`, and simplify the wedge formula. | `:= sorry` existence proposition |
| `Module.Determinant.tensorIsoOfExact_spec` | Project the formula from the witness selected by `tensorIsoOfExact`. | `:= sorry` specification proposition |

## Data audit

`determinantTensorIso` is selected from a proposition that includes uniqueness and is accompanied by
`determinantTensorIso_spec`.  `shortComplexOfExact` has explicit universe-lifted maps; only its
zero-composite law is deferred.  `tensorIsoOfExact` is selected from the source-faithful existence
statement and is accompanied by `tensorIsoOfExact_spec`.  No whole non-Prop declaration is
implemented by `sorry`.
