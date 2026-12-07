# Flat local maps and completion: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `AdicCompletion.mapLocal_flat_iff` | States preservation and reflection of flatness for the canonical completion map of an arbitrary local homomorphism. |
| `AdicCompletion.mapLocal_bijective_of_flat` | Isolates the stronger flat/maximal-ideal/residue-field criterion as bijectivity of that explicit map. |

The first theorem accepts the ring homomorphism explicitly and uses
`[IsLocalHom f]` as its canonical locality property. The second uses an Algebra
structure so module flatness is available, while maximal-ideal equality and
residue-field bijectivity remain explicit map-specific evidence. It stops at
`Function.Bijective`: constructing a `RingEquiv` here would select inverse data
from a deferred proof.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/AdicCompletion/LocalMap/Flat.lean` have bodies exactly
`:= sorry`:

1. `AdicCompletion.mapLocal_flat_iff`
2. `AdicCompletion.mapLocal_bijective_of_flat`
