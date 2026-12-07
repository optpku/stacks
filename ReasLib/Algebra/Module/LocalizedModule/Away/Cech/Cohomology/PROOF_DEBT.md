# Extended Cech cohomology: API design and proof debt

This leaf records the four independent cohomological consequences of Stacks
tag `0G6K` against the canonical extended alternating Cech complex.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.isZero_of_gt` | Uses the family length `r` as the sharp public bound and returns categorical `IsZero`, which composes with homological APIs. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.exists_pow_smul_eq_zero` | Preserves the source's elementwise positive-power statement, including the explicit condition `1 <= n`. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.support_subset_zeroLocus` | Packages the elementwise torsion result into the geometric support statement using the canonical span of `Set.range f`. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.isZero_of_exists_isUnit_span` | States the strongest source-facing vanishing criterion at the coefficient-module action `R -> Module.End R M`, rather than requiring the ring element itself to be a unit. | `:= sorry`. |

The four clauses remain separate declarations because they have different
consumers and assumptions. No finiteness, Noetherian, or finite-generation
hypothesis is added beyond the finite family already encoded by `Fin r`.

## Exact proof-unit manifest

All declarations in
`ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Cohomology.lean` have bodies
exactly `:= sorry`:

1. `LocalizedModule.Away.Cech.Alternating.Cohomology.isZero_of_gt`
2. `LocalizedModule.Away.Cech.Alternating.Cohomology.exists_pow_smul_eq_zero`
3. `LocalizedModule.Away.Cech.Alternating.Cohomology.support_subset_zeroLocus`
4. `LocalizedModule.Away.Cech.Alternating.Cohomology.isZero_of_exists_isUnit_span`

