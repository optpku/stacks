# Ind-smooth maps and regularity: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.IndSmooth.regular_of_noetherianFibers` | Places the implication under the source predicate namespace and records the exact extra condition needed to pass from ind-smoothness to regularity. |

Both ind-smoothness and the dependent Noetherian-fiber family are explicit
proof arguments. They are inputs to this implication, not canonical instances
that should affect global typeclass search. No finite-presentation hypothesis is
introduced: the point of this API is the ind-smooth generality.

## Exact proof-unit manifest

The declaration `RingHom.IndSmooth.regular_of_noetherianFibers` in
`ReasLib/RingTheory/Regular/IndSmooth.lean` has body exactly `:= sorry`.
