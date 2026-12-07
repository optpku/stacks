# Lemma 15.42.2 API rationale

This file recalls normality ascent along a regular map and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.Regular.isNormalRing` | Packages flatness and geometrically regular fibers exactly where both are needed to ascend normality between Noetherian rings. |

Normal source and both Noetherian assumptions remain source-faithful canonical properties; no
normalization data is selected.
