# Proof Debt: p-Bases

The monomial family is explicit data, and the compositum is imported from its neutral Frobenius
owner. The remaining debt consists only of proposition-valued equivalences and projections for
the p-basis predicate.

| Proof unit | Required mathematical content |
| --- | --- |
| `FieldExtension.PBasis.isBasis_iff_monomial_span` | Compare generation by the family with spanning by its restricted monomials over the p-power compositum. |
| `FieldExtension.PBasis.IsBasis.independent` | Project the representation-independent `IsIndependent` clause of `IsBasis`. |
| `FieldExtension.PBasis.IsBasis.adjoin_eq_top` | Project the field-generation clause of `IsBasis`. |

## API design reasons

| Declaration | Design reason |
| --- | --- |
| `FieldExtension.PBasis.monomial` | Uses finitely supported `Fin p` exponents, the precise finite restricted-monomial data needed by p-independence. |
| `FieldExtension.PBasis.IsIndependent` | Defines independence directly over the Frobenius compositum and remains an abbreviation for transparent reduction. |
| `FieldExtension.PBasis.IsBasis` | Adds only the adjoin-equals-top condition to independence, matching the source definition. |
| `FieldExtension.PBasis.isBasis_iff_monomial_span` | Supplies the linear-algebraic spanning view without changing the root predicate. |
| `FieldExtension.PBasis.IsBasis.independent` | Gives the first defining component a stable namespaced projection. |
| `FieldExtension.PBasis.IsBasis.adjoin_eq_top` | Gives the generation component the corresponding stable projection. |

`monomial`, `IsIndependent`, and `IsBasis` are explicit definitions and have no
`sorryAx`. The three theorem declarations in
`ReasLib/FieldTheory/PBasis.lean` have bodies exactly `:= sorry`.
