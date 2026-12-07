# Cohen-Macaulayness along regular maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.cohenMacaulayRing` | Provides the ring-level ascent theorem at the regular-map boundary, reusing the generic flat-fiber Serre machinery below it. |

`CohenMacaulayRing R` already carries the required source-side finiteness, so an
extra `IsNoetherianRing R` parameter would be redundant. The target remains
explicitly Noetherian. The regularity proof is an ordinary argument rather than
an ambient instance because it belongs to the chosen map.

## Exact proof-unit manifest

The declaration `RingHom.Regular.cohenMacaulayRing` in
`ReasLib/RingTheory/Regular/CohenMacaulay.lean` has body exactly `:= sorry`.
