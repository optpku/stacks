# Lemma 15.41.3 API rationale

This file recalls regularity under essentially-finite-type base change and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.Regular.baseChange_of_essFiniteType` | States the valid stability boundary on the actual tensor-product structure map, keeping the selected base-change algebra and its essential finite type explicit. |

The facade deliberately does not advertise unrestricted base change and constructs no alternate
tensor-product map.
