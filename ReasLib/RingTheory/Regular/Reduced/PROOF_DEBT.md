# Reducedness along regular maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.isReduced` | Composes the regular-map fiber theorem with the generic flat-map ascent theorem, giving consumers the ring-level conclusion directly. |

The regularity proof is explicit because it is the map-specific input. Source
and target Noetherianity, together with source reducedness, remain typeclass
assumptions because they are stable properties of the selected rings. The
theorem does not duplicate fiberwise reducedness; it reuses
`RingHom.Regular.isReduced_fiber` and the generic `HasReducedFibers` API.

## Exact proof-unit manifest

The declaration `RingHom.Regular.isReduced` in
`ReasLib/RingTheory/Regular/Reduced.lean` has body exactly `:= sorry`.
