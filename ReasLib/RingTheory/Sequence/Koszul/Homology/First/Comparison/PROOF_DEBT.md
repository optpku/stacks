# First Koszul homology comparison: API design and proof debt

This leaf compares the explicit low-degree first-homology model with degree one
homology of the full tensor Koszul complex for Stacks tag `062E`.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `KoszulComplex.Homology.H1.Comparison.basisVector` | Reuses the standard `Fin n` basis vector in all degree-two formulas. | Transparent basis data; no `sorryAx`. |
| `KoszulComplex.Homology.H1.Comparison.elementaryTwoTensor` | Gives the map associated to one ordered pair of basis vectors explicitly through left wedge and tensor product. | Explicit linear map; no `sorryAx`. |
| `KoszulComplex.Homology.H1.Comparison.degreeTwoMap` | Sums the elementary maps with `LinearMap.lsum`, fixing the left comparison component rather than selecting a surjection. | Explicit linear map; no `sorryAx`. |
| `KoszulComplex.Homology.H1.Comparison.degreeTwoMap_surjective` | Isolates the exterior-basis spanning argument. | `:= sorry`. |
| `KoszulComplex.Homology.H1.Comparison.degreeTwoMap_epi` | Exposes the categorical epi instance needed by the short-complex homology criterion. | `:= sorry`; Prop instance only. |
| `KoszulComplex.Homology.H1.Comparison.degreeOneEquiv` | Composes the degree-one exterior equivalence with finite-product tensor distribution. | Explicit linear equivalence; no `sorryAx`. |
| `KoszulComplex.Homology.H1.Comparison.degreeOneMap` | Uses the inverse of that displayed equivalence in the direction required by the short-complex map. | Transparent morphism view; no `sorryAx`. |
| `KoszulComplex.Homology.H1.Comparison.degreeZeroEquiv` | Uses the canonical degree-zero exterior and tensor-unit equivalences. | Explicit linear equivalence; no `sorryAx`. |
| `KoszulComplex.Homology.H1.Comparison.degreeZeroMap` | Gives its inverse in the source-to-full-model direction. | Transparent morphism view; no `sorryAx`. |
| `KoszulComplex.Homology.H1.Comparison.fullModel` | Names the canonical `2,1,0` short-complex truncation that computes first homology. | Transparent data view inheriting the Koszul complex law debt. |
| `KoszulComplex.Homology.H1.Comparison.relationBoundary_naturality` | States compatibility of the explicit relation boundary with the degree-two/one comparison. | `:= sorry`. |
| `KoszulComplex.Homology.H1.Comparison.linearCombination_naturality` | States compatibility of the linear-combination map with the degree-one/zero comparison. | `:= sorry`. |
| `KoszulComplex.Homology.H1.Comparison.modelMap` | Bundles the three displayed components and two named commutative squares. | Explicit short-complex map with Prop law debt. |
| `KoszulComplex.Homology.H1.Comparison.modelMap_homologyMap_isIso` | Applies the epi-iso-mono homology criterion without choosing an inverse map. | `:= sorry`; Prop instance only. |
| `KoszulComplex.Homology.H1.Comparison.fullHomologyIso` | Uses the canonical homology/truncation isomorphism of the full complex. | Explicit canonical isomorphism inheriting lower complex law debt. |
| `KoszulComplex.Homology.H1.Comparison.comparison` | Composes the explicit model homology map with `fullHomologyIso.inv`, fixing the comparison morphism. | Explicit morphism data with inherited Prop debt. |
| `KoszulComplex.Homology.H1.Comparison.comparison_isIso` | Records that the fixed comparison is an isomorphism. | `:= sorry`; Prop instance only. |
| `KoszulComplex.Homology.H1.isH1RegularOn_iff_isZero` | Connects the canonical homology-vanishing predicate to the explicit low-degree model used by computations. | `:= sorry`. |

The owner stays in the common universe required by the current tensor
`ModuleCat` API. It never obtains a comparison map from surjectivity or an
`IsIso` proof: all three components and the final morphism are defined first.

## Concrete-data audit

`basisVector`, `elementaryTwoTensor`, `degreeTwoMap`, `degreeOneEquiv`,
`degreeOneMap`, `degreeZeroEquiv`, and `degreeZeroMap` have no `sorryAx`.
`modelMap` inherits only its two naturality proofs. `comparison` inherits those
proofs and the categorical `IsIso` facts, but its underlying composite is
explicit. No non-Prop datum is hidden behind `Nonempty` or `Exists`.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Sequence/Koszul/Homology/First/Comparison.lean` have bodies
exactly `:= sorry`:

1. `KoszulComplex.Homology.H1.Comparison.degreeTwoMap_surjective`
2. `KoszulComplex.Homology.H1.Comparison.degreeTwoMap_epi`
3. `KoszulComplex.Homology.H1.Comparison.relationBoundary_naturality`
4. `KoszulComplex.Homology.H1.Comparison.linearCombination_naturality`
5. `KoszulComplex.Homology.H1.Comparison.modelMap_homologyMap_isIso`
6. `KoszulComplex.Homology.H1.Comparison.comparison_isIso`
7. `KoszulComplex.Homology.H1.isH1RegularOn_iff_isZero`

