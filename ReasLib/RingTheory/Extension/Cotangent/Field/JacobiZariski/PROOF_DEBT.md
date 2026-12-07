# Jacobi-Zariski for towers of fields: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.H1Cotangent.liftBaseChange_map_injective` | Adds precisely the left-edge injectivity special to towers of fields; the middle exactness and final surjectivity already have canonical Mathlib owners. |

The theorem is stated on `LinearMap.liftBaseChange M (H1Cotangent.map ...)`, the
same canonical arrow used by the general Jacobi-Zariski sequence. It requires
only the three field structures and scalar tower; no finite-type or finiteness
hypothesis is imposed.

## Exact proof-unit manifest

The declaration `Algebra.H1Cotangent.liftBaseChange_map_injective` in
`ReasLib/RingTheory/Extension/Cotangent/Field/JacobiZariski.lean` has body
exactly `:= sorry`.
