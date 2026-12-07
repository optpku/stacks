# Lemma 15.15.3 API rationale

This file recalls the projective-map criterion from the reusable universally-injective owner and
has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `LinearMap.UniversallyInjective.iff_injective_of_projective_of_annihilator` | Places the equivalence in the target property namespace and assumes only the annihilator condition actually used, so it applies beyond auto-associated rings. |

Projectivity stays canonical instance structure on source and target modules; the annihilator
hypothesis remains explicit proof data. The facade adds no tensor notation or temporary instances.
