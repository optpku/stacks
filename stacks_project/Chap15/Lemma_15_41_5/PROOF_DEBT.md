# Lemma 15.41.5 API rationale

This file recalls the ind-smooth-to-regular conversion and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.IndSmooth.regular_of_noetherianFibers` | Lives under the source property namespace and keeps Noetherianity of every fiber as explicit dependent proof data, without adding finite presentation. |

The theorem returns map regularity directly and installs no ambient fiber instances.
