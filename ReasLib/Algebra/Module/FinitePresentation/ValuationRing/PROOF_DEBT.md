# Finite presentation over valuation rings: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Algebra.FinitePresentation.ofFlatFiniteTypeValuationRing` | 5/5 | Packages the valuation-ring coherence result directly for flat finite-type algebras. | `:= sorry` |
| `Module.FinitePresentation.ofFiniteFlatFiniteTypeValuationRing` | 5/5 | Separates the module theorem: `M` is finite over `B` but flat only over the valuation base `A`, exactly the hypotheses used in descent. | `:= sorry` |
| `Algebra.EssFinitePresentation.ofFlatEssFiniteTypeLocalValuationRing` | 5/5 | Gives the localized algebra statement under the source's local-map hypothesis; locality is not imposed on the finite-type theorem above. | `:= sorry` |
| `Module.FinitePresentation.ofFiniteFlatEssFiniteTypeLocalValuationRing` | 5/5 | Provides the corresponding finite-module result without choosing a finite-type neighborhood or localization presentation. | `:= sorry` |

`ValuationRing A` is paired with the domain structure expected by the current
Mathlib valuation-ring API.  In the essential forms, `IsLocalRing B` and
`IsLocalHom (algebraMap A B)` remain canonical class assumptions.  The algebra,
module, and scalar tower are all standard owner structures; no proof-local
instances or presentation witnesses appear in the public statements.

## Exact proof-unit manifest

Every item below is declared in
`ReasLib/Algebra/Module/FinitePresentation/ValuationRing.lean` with body exactly
`:= sorry`:

1. `Algebra.FinitePresentation.ofFlatFiniteTypeValuationRing`
2. `Module.FinitePresentation.ofFiniteFlatFiniteTypeValuationRing`
3. `Algebra.EssFinitePresentation.ofFlatEssFiniteTypeLocalValuationRing`
4. `Module.FinitePresentation.ofFiniteFlatEssFiniteTypeLocalValuationRing`
