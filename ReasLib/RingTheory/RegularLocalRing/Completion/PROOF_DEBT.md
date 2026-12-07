# Regular local rings and completion: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `isRegularLocalRing_iff_isRegularLocalRing_maximalIdeal_adicCompletion` | States the symmetric ring-property criterion while spelling out the canonical ideal and completion carrier in the name and type. |

The root-level name matches existing `IsRegularLocalRing` API style. The theorem
requires only a Noetherian local ring; no domain hypothesis is added, since
regular-locality itself supplies the relevant consequence in each direction.

## Exact proof-unit manifest

The declaration
`isRegularLocalRing_iff_isRegularLocalRing_maximalIdeal_adicCompletion` in
`ReasLib/RingTheory/RegularLocalRing/Completion.lean` has body exactly
`:= sorry`.
