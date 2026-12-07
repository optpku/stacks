# Local-ring pair Henselization: API design and proof debt

This leaf identifies the pair Henselization at `maximalIdeal A` with Mathlib's canonical local
ring Henselization for tag `0A03`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `localRing_henselization_isHenselizationOf` | 5/5 | The unbundled theorem is useful for explicit transport and avoids forcing typeclass synthesis when a proof term is already being manipulated. | `:= sorry` |
| `localRing_henselization.instIsHenselizationOf` | 5/5 | The same fact is canonical for this fixed target ring, so a namespaced global instance lets existing `IsHenselizationOf` APIs apply without local adapter instances. | `:= sorry` |

The right-adjoint witness is installed only as a local implementation instance because the file
specializes the general pair-Henselization owner; exporting a second global right-adjoint instance
would compete with the canonical theorem. `IsLocalRing A` is structural and bracketed, while `A`
remains explicit. No Noetherian hypothesis is needed.

## Exact proof-unit manifest

Both declarations are in `ReasLib/RingTheory/Henselian/Pair/Local.lean` with bodies exactly
`:= sorry`.

1. `localRing_henselization_isHenselizationOf` -- verify the local Henselization universal
   property from the pair adjunction.
2. `localRing_henselization.instIsHenselizationOf` -- expose the preceding canonical fact to
   instance search.
