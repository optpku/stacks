# Syntomic and local complete-intersection maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Syntomic.iff_flat_and_isLocalCompleteIntersection` | Gives the intrinsic decomposition of syntomicity into its flat and local-complete-intersection components. |
| `RingHom.Syntomic.iff_isLocalCompleteIntersection_of_flat` | Removes the redundant flat conjunct when a consumer already has an explicit flatness proof. |

Both declarations are map-first and live in `RingHom.Syntomic`; no auxiliary
algebra structure, presentation, or local instance appears in the public API.
The second theorem intentionally takes flatness as an explicit proof because it
is often a local fact rather than canonical typeclass data.

## Exact proof-unit manifest

Both declarations in
`ReasLib/RingTheory/RingHom/Syntomic/LocalCompleteIntersection.lean` have bodies
exactly `:= sorry`:

1. `RingHom.Syntomic.iff_flat_and_isLocalCompleteIntersection`
2. `RingHom.Syntomic.iff_isLocalCompleteIntersection_of_flat`
