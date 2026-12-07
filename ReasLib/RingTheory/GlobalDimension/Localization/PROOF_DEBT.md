# Proof Debt: Local Global-Dimension Criteria

The owner adds only Prop-valued localization criteria. It chooses no modules, resolutions, or
localization data.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Localization/AtPrime` | `HasGlobalDimensionLE.iff_forall_atMaximal`, `HasGlobalDimensionLE.iff_forall_atPrime`, `IsFiniteGlobalDimensionRing.iff_exists_uniform_atMaximal`, `IsFiniteGlobalDimensionRing.iff_exists_uniform_atPrime` | The forward directions use localization stability. For the reverse directions, reduce global dimension to ideal quotients and apply Mathlib's maximal/prime local criteria for projective dimension; then add or remove the existential uniform bound. |
