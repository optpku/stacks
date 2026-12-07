# Etale base-change comparisons: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.H1Cotangent.presentationBaseChangeComparison` | Exposes the degree `-1` comparison as an explicit linear map for an arbitrary compatible square and chosen presentation. |
| `Algebra.H1Cotangent.presentationBaseChangeComparison_bijective_of_indEtale` | States the reusable ind-etale invariance theorem before specializing to local constructions. |
| `KaehlerDifferential.baseChangeComparison` | Exposes the degree `0` comparison on Kahler differentials independently of degree `-1`. |
| `KaehlerDifferential.baseChangeComparison_bijective_of_indEtale` | Gives the parallel general ind-etale invariance result for differentials. |
| `Algebra.H1Cotangent.presentationBaseChangeComparison_bijective_of_henselization` | Specializes the degree `-1` theorem to the canonical map on henselizations. |
| `KaehlerDifferential.baseChangeComparison_bijective_of_henselization` | Specializes the degree `0` theorem to henselizations. |
| `Algebra.H1Cotangent.presentationBaseChangeComparison_bijective_of_strictHenselization` | Specializes the degree `-1` theorem to strict henselizations. |
| `KaehlerDifferential.baseChangeComparison_bijective_of_strictHenselization` | Specializes the degree `0` theorem to strict henselizations. |

The generic comparisons accept all five algebra and scalar-tower structures
explicitly required by a compatible square. Henselization and strict
henselization appear only in convenience theorems, leaving the core reusable
for any pair of ind-etale base changes. Degree `-1` and degree `0` stay separate
because downstream arguments often use only one side.

## Concrete-data audit

`KaehlerDifferential.baseChangeComparison` is explicit map data and does not
depend on `sorryAx`. The presentation-level degree `-1` map is an abbreviation
of the canonical Jacobi-Zariski map and inherits only its Prop-valued
cycle-membership proof. None of the six bijectivity theorems selects an inverse
or packages an equivalence.

## Exact proof-unit manifest

The following six declarations in
`ReasLib/RingTheory/Extension/Cotangent/JacobiZariski/EtaleBaseChange.lean` have
bodies exactly `:= sorry`:

1. `Algebra.H1Cotangent.presentationBaseChangeComparison_bijective_of_indEtale`
2. `KaehlerDifferential.baseChangeComparison_bijective_of_indEtale`
3. `Algebra.H1Cotangent.presentationBaseChangeComparison_bijective_of_henselization`
4. `KaehlerDifferential.baseChangeComparison_bijective_of_henselization`
5. `Algebra.H1Cotangent.presentationBaseChangeComparison_bijective_of_strictHenselization`
6. `KaehlerDifferential.baseChangeComparison_bijective_of_strictHenselization`
