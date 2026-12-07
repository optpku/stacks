# Proof debt: locally pre-valuation finite presentations

This manifest tracks the local-to-global classification theorem deferred in
`ReasLib.Algebra.Module.FinitePresentation.LocallyPreValuationRing`.

| Declaration | Proof route | Status |
|---|---|---|
| `Module.FinitePresentation.existsRetractDirectSumPrincipalQuotients_of_localizedPreValuationRing` | Localize the 0ASM lifting problem at maximal ideals, solve it with 0ASP, detect global surjectivity, and shrink the resulting retract to finite support. | `:= sorry` |

The finite family and retraction maps are existential source data; the library
does not install a noncanonical global decomposition.
