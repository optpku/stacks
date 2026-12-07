# Weakly unramified height-one branches: API design and proof debt

`HeightOneLocalization.algebra` is the explicit canonical localization algebra
obtained from a supplied lying-over proof.  `IsWeaklyUnramifiedBranch` and
`HasWeaklyUnramifiedBranches` are concrete predicates.  Deferred declarations
are Prop-valued and choose branch/root data only where the mathematical source
itself asserts existence.

## Exact proof-unit manifest

| Declaration | Required mathematical content | Proof body |
|---|---|---|
| `HeightOneLocalization.isDiscreteValuationRing` | A height-one localization of a Noetherian normal domain is a DVR. | `:= sorry` |
| `HeightOneLocalization.isExtensionOfValuationRings` | Localize the flat lying-over branch and prove the resulting valuation-ring map is local and injective. | `:= sorry` |
| `HeightOneLocalization.HasWeaklyUnramifiedBranches.existsBranch` | Eliminate the branch-existence predicate at a chosen source prime. | `:= sorry` |
| `HeightOneLocalization.exists_unit_mul_pow_of_map_eq_unit_mul_pow` | Divide all height-one orders by `n` using weakly unramified branches, descend the divisor ideal, and recover a generator up to a unit. | `:= sorry` |
