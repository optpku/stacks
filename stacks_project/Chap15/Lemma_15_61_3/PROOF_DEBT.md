# Lemma 15.61.3 integration

The source recalls the source-faithful flat Tor base-change comparison over tensor-product
algebras.

## API design reasons

| Recalled API | Design reason |
|---|---|
| `Tor.TensorAction.obj` | Identifies the canonical `A tensor_R B` action on Tor. |
| `Flat.BaseChange.productMap` | Uses the two normalized factor maps to construct the correct acting-ring map. |
| `Flat.BaseChange.comparison` | Exposes the concrete comparison morphism before invertibility. |
| `comparison_isIso` | Keeps base and factor flatness as explicit proposition evidence. |

The source has no proof unit. The complete construction and law manifest are recorded in the Tor
BaseChange debt file.
