# Example 10.55.5 proof debt

This manifest lists every direct `sorry` in `Example_10_55_5.lean` and its
support tree. Each bullet is one proposition-valued proof unit. The only
declaration with multiple placeholders is `equalEndpointProjectiveProductModule`:
its module carrier is explicit, while the two placeholders prove finiteness and
projectivity. No concrete object, map, operation, equivalence, or witness is
selected by `sorry`.

## Main statement (2)

- `Polynomial.EqualEndpoint.K0.finiteGenericRank_bijective`
- `Polynomial.EqualEndpoint.K0.exists_projectiveEquiv`

## ProjectiveClutching (1)

- `equalEndpointSourceClauses_noArgs`

## InvertibleSubmoduleBoundary (3)

- `equalEndpointConductorMul_mem_invertibleSubmoduleUnit`
- `equalEndpointInvertibleSubmoduleUnit_affine_mem_of_endpointRatio`
- `equalEndpointSubmoduleUnit_eq_lineSubmoduleUnit_of_generators`

## VectorTransvections (6)

- `equalEndpointVectorClutchingTransvectionLeftVector_add`
- `equalEndpointVectorClutchingTransvectionLeftVector_smul`
- `equalEndpointVectorClutchingTransvectionRightVector_add`
- `equalEndpointVectorClutchingTransvectionRightVector_smul`
- `equalEndpointVectorClutchingModule_oneToModule_smul`
- `equalEndpointVectorClutchingModule_finite`

## VectorClutchingBasics (3)

- `equalEndpointPolynomialMulModule_algebraMap_injective`
- `equalEndpointPolynomialMulModule_smul_eq_mul`
- `equalEndpointVectorClutchingCondition_smul`

## SL2StableProduct (1)

- `equalEndpointLineSubmodule_oneToLine_smul`

## RankProduct (3)

- `equalEndpointProjectiveProductModule.property.1` (`Module.Finite`)
- `equalEndpointProjectiveProductModule.property.2` (`Module.Projective`)
- `equalEndpointProjectiveClass_prod`

## DiagonalClutching (2)

- `equalEndpointConductorMul_X_pow_mem_span_pair`
- `equalEndpointConductorMul_mem_span_pair`

## VectorPresentation (2)

- `equalEndpointProjectiveRank_eq_of_linearEquiv`
- `equalEndpointUnitsToPic_surjective`

## MilnorLineUnits (11)

- `equalEndpointLineSubmodule_mul_le`
- `equalEndpointLineSubmodule_le_span_three`
- `equalEndpointLineSubmodule_eq_span_three`
- `equalEndpointLineSubmodule_finite`
- `equalEndpointLineSubmodule_one_eq_one`
- `equalEndpointLinePolynomial_mul_expanded`
- `equalEndpointLineSubmodule_line_add_conductor_mem_mul`
- `equalEndpointLineSubmodule_conductor_X_mem_mul`
- `equalEndpointLineSubmodule_conductor_mem_mul`
- `equalEndpointLineSubmodule_mul_eq`
- `equalEndpointPolynomialMulModule_unit_spanSingleton_eq_one`

## AbstractRankProduct (1)

- `addEquivRankProductOfTwoSidedInverse`
