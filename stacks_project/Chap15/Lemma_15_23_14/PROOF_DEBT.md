# Lemma 15.23.14 API rationale

This file recalls the torsion-free local bijectivity criterion and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `LinearMap.bijective_of_localized_bijective_or_depth_ge_two` | Uses canonical torsion-freeness of the codomain to remove the associated-prime nonmembership clause while retaining the primewise map/depth alternative. |

This ergonomic specialization remains distinct from the more general associated-prime theorem and
introduces no selected prime or localization model.
