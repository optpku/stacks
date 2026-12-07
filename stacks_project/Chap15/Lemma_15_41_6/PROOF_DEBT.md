# Lemma 15.41.6 API rationale

This file recalls the field-extension characterization of regular maps and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.Regular.algebraMap_iff_isSeparableOver` | Isolates the field-only simplification where fiber regularity is equivalent to Stacks-style separability, without imposing finite dimensionality. |

Keeping this theorem separate prevents separability vocabulary from entering the general ring-map
definition.
