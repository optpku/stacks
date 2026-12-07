# Completion and Krull dimension: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `AdicCompletion.ringKrullDim_eq` | Places maximal-ideal completion invariance under the completion namespace and returns an equality directly usable by dimension calculations. |

The theorem is specialized to Noetherian local rings because the maximal ideal
is canonical there and the faithful-flat/going-down dimension argument needs
the stated finiteness. No domain or catenary hypothesis is imposed.

## Exact proof-unit manifest

The declaration `AdicCompletion.ringKrullDim_eq` in
`ReasLib/RingTheory/Completion/Dimension.lean` has body exactly `:= sorry`.
