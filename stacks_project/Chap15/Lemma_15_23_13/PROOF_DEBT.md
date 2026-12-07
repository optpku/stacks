# Lemma 15.23.13 API rationale

This file recalls the associated-prime local bijectivity criterion and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `LinearMap.bijective_of_localized_bijective_or_depth_ge_two_and_not_mem_associatedPrimes` | Keeps the local disjunction explicit at every prime, avoiding a chosen associated prime and separating map localization from depth and nonmembership facts. |

The theorem is map-generic and does not assume torsion-freeness merely to discharge the final
nonmembership branch.
