# Lemma 15.22.12 API rationale

This file recalls torsion-freeness of linear-map modules and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `inferInstance : Module.IsTorsionFree R (M ->ₗ[R] N)` | Checks the source statement in its typed domain specialization and confirms no local function-module instance is required. |
| `LinearMap.instIsTorsionFree` | Records the canonical owner, which works under the more general semiring and additive-commutative-monoid assumptions. |

The property depends only on torsion-freeness of the codomain. No finiteness, basis, or function
extensionality wrapper is added.
